import html as _html
import imaplib
import json
import logging
import os
import re
import secrets
import sqlite3
import ssl
import threading
import time
import urllib.parse
import urllib.request
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from email import message_from_bytes
from email.header import decode_header, make_header
from email.utils import parseaddr, parsedate_to_datetime
from typing import Callable, Optional
from flask import Flask, request, jsonify
from flask_cors import CORS

logging.basicConfig(level=logging.INFO)
log = logging.getLogger("samsungtrades_gateway")

app = Flask(__name__)
CORS(app)

DB_FILE = "samsungtrades.db"
FIREBASE_DB_URL = os.getenv(
    "FIREBASE_DB_URL",
    "https://samsungtrades-16334-default-rtdb.firebaseio.com"
).rstrip("/")


def get_db():
    conn = sqlite3.connect(DB_FILE, timeout=10)
    conn.row_factory = sqlite3.Row
    return conn


@dataclass(frozen=True)
class Config:
    gmail_address: str = "dhansinghthakur210@gmail.com"
    gmail_app_password: str = "nygj hndl vrlw gjkn"
    upi_id: str = "visshuthakur@fam"
    store_name: str = "SAMSUNG TRADES"

    imap_server: str = "imap.gmail.com"
    imap_port: int = 993
    imap_timeout: int = 20
    max_fetch: int = 10

    sender_domains: tuple = ("famapp.in", "famapp.com", "fampay.in", "famapp.co")
    require_auth: bool = True

    min_amount: int = 100
    max_amount: int = 100000
    referral_commission_rate: float = 0.10

    @property
    def configured(self) -> bool:
        return bool(self.gmail_address and self.gmail_app_password and self.upi_id)


@dataclass
class Hooks:
    get_db: Callable[[], sqlite3.Connection]


def epoch_now() -> int:
    return int(time.time())


def new_order_id() -> str:
    return "ST" + time.strftime("%y%m%d%H%M%S", time.gmtime()) + secrets.token_hex(2).upper()


def normalize_utr(raw) -> Optional[str]:
    if raw is None:
        return None
    s = str(raw).strip()
    s = re.sub(
        r"(?i)^(?:fam\s*pay|fam\s*app|fam|utr|upi\s*ref|upi\s*txn|txn|transaction|ref)"
        r"[\s\-_]*(?:transaction|txn|upi|ref)?[\s\-_]*(?:id|no|number|num)?\.?\s*[:#\-]\s*",
        "",
        s,
    )
    s = re.sub(r"[\s\-_]", "", s).upper()
    if not re.fullmatch(r"[A-Z0-9]{8,40}", s) or not re.search(r"\d", s):
        return None
    m = re.fullmatch(r"FMPIB(\d{6,14})", s)
    return m.group(1) if m else s


def utr_aliases(utr) -> list:
    u = str(utr or "").strip().upper()
    out = [u]
    m = re.fullmatch(r"FMPIB(\d{6,14})", u)
    if m:
        out.append(m.group(1))
    elif re.fullmatch(r"\d{6,14}", u):
        out.append("FMPIB" + u)
    return out


def _decode_header_value(v) -> str:
    try:
        return str(make_header(decode_header(v or "")))
    except Exception:
        return str(v or "")


def _html_to_text(h: str) -> str:
    h = re.sub(r"(?is)<(script|style).*?</\1>", " ", h)
    h = re.sub(r"(?i)<br\s*/?>|</p>|</tr>|</div>|</li>", "\n", h)
    h = re.sub(r"<[^>]+>", " ", h)
    return _html.unescape(h)


def _email_text(msg) -> str:
    chunks = []
    for part in msg.walk():
        if part.get_content_maintype() == "multipart":
            continue
        ctype = part.get_content_type()
        if ctype not in ("text/plain", "text/html"):
            continue
        try:
            payload = part.get_payload(decode=True)
        except Exception:
            continue
        if not payload:
            continue
        try:
            txt = payload.decode(part.get_content_charset() or "utf-8", errors="replace")
        except LookupError:
            txt = payload.decode("utf-8", errors="replace")
        chunks.append(txt if ctype == "text/plain" else _html_to_text(txt))
    return "\n".join(chunks).replace("\xa0", " ")[:200_000]


_CUR = r"(?:₹|\brs\.?|\binr\b)"
_NUM = r"([0-9][0-9,]*(?:\.[0-9]{1,2})?)"
_AMT_KEYED = (
    re.compile(r"(?:received|credited|credit|payment\s+of|paid|deposited|amount)[^0-9₹\n]{0,40}?" + _CUR + r"\s*" + _NUM, re.I),
    re.compile(_CUR + r"\s*" + _NUM + r"\s*(?:has\s+been\s+|was\s+)?(?:received|credited|paid)", re.I),
)
_AMT_ANY = re.compile(_CUR + r"\s*" + _NUM, re.I)


def _to_paise(s) -> Optional[int]:
    try:
        d = Decimal(s.replace(",", "")) * 100
    except (InvalidOperation, AttributeError):
        return None
    return int(d) if d == d.to_integral_value() else None


def parse_amount_paise(text: str) -> Optional[int]:
    keyed = {p for rx in _AMT_KEYED for m in rx.finditer(text) if (p := _to_paise(m.group(1))) is not None}
    if len(keyed) == 1:
        return next(iter(keyed))
    if len(keyed) > 1:
        return None
    anyv = {p for m in _AMT_ANY.finditer(text) if (p := _to_paise(m.group(1))) is not None}
    return next(iter(anyv)) if len(anyv) == 1 else None


_UTR_LABELED = re.compile(r"(?:\butr\b|upi\s*ref|transaction\s*id|txn\s*id|ref\s*id)\s*[:#\-]?\s*([A-Za-z0-9]{8,40})\b", re.I)
_TOKEN = re.compile(r"\b[A-Za-z0-9]{8,40}\b")


def utr_in_text(text: str, utr: str) -> bool:
    labeled = {m.group(1).upper() for m in _UTR_LABELED.finditer(text)}
    tokens = {t.upper() for t in _TOKEN.findall(text)}
    for u in utr_aliases(utr):
        if u in labeled or u in tokens:
            return True
    return False


def _domain_allowed(cfg: Config, dom: str) -> bool:
    dom = (dom or "").lower().strip(".")
    return any(dom == d or dom.endswith("." + d) for d in cfg.sender_domains)


def _auth_ok(cfg: Config, msg) -> bool:
    if not cfg.require_auth:
        return True
    for h in (msg.get_all("Authentication-Results") or []):
        hs = re.sub(r"\s+", " ", str(h)).lower()
        if "mx.google.com" in hs and ("dkim=pass" in hs or "spf=pass" in hs):
            return True
    return False


def parse_payment_email(cfg: Config, msg, utr: str, arrival_ts: Optional[int] = None) -> dict:
    info = {
        "sender_domain": "",
        "sender_ok": False,
        "auth_ok": False,
        "utr_match": False,
        "amount_paise": None,
        "paid_at": None,
        "subject": "",
    }
    try:
        info["subject"] = _decode_header_value(msg.get("Subject", ""))[:120]
        dom = parseaddr(_decode_header_value(msg.get("From", "")))[1].rsplit("@", 1)[-1].lower()
        info["sender_domain"] = dom
        info["auth_ok"] = _auth_ok(cfg, msg)
        info["sender_ok"] = bool(dom) and _domain_allowed(cfg, dom) and info["auth_ok"]
        text = _email_text(msg)
        info["utr_match"] = utr_in_text(text, utr)
        info["amount_paise"] = parse_amount_paise(text)
        hdr_ts = None
        try:
            dt = parsedate_to_datetime(str(msg.get("Date", "")))
            hdr_ts = int(dt.timestamp())
        except Exception:
            pass
        info["paid_at"] = arrival_ts or hdr_ts or epoch_now()
    except Exception as e:
        log.warning(f"parse error: {e}")
    return info


class GmailClient:
    def __init__(self, cfg: Config):
        self.cfg = cfg
        self._lock = threading.Lock()

    def _connect(self):
        ctx = ssl.create_default_context()
        M = imaplib.IMAP4_SSL(
            self.cfg.imap_server,
            self.cfg.imap_port,
            ssl_context=ctx,
            timeout=self.cfg.imap_timeout,
        )
        M.login(self.cfg.gmail_address, self.cfg.gmail_app_password)
        return M

    def search_utr(self, utr: str):
        if not self.cfg.configured:
            return "error", [], "not_configured"
        try:
            with self._lock:
                M = self._connect()
                emails = []
                for mailbox in ("INBOX", '"[Gmail]/All Mail"'):
                    try:
                        M.select(mailbox, readonly=True)
                    except Exception:
                        continue
                    typ, data = M.search(None, "TEXT", f'"{utr}"')
                    if typ == "OK" and data and data[0]:
                        for num in data[0].split()[-self.cfg.max_fetch:]:
                            _, f_data = M.fetch(num, "(BODY.PEEK[])")
                            if f_data and isinstance(f_data[0], tuple):
                                emails.append(parse_payment_email(self.cfg, message_from_bytes(f_data[0][1]), utr))
                        if emails:
                            break
                M.logout()
                return "ok", emails, ""
        except Exception as e:
            log.error(f"IMAP error: {e}")
            return "error", [], str(e)


class SamsungTradesGateway:
    def __init__(self, cfg: Config, hooks: Hooks):
        self.cfg = cfg
        self.h = hooks
        self.mail = GmailClient(cfg)

    def init(self):
        conn = self.h.get_db()
        cur = conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS pending_payments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                order_id TEXT NOT NULL UNIQUE,
                amount INTEGER NOT NULL,
                status TEXT DEFAULT 'pending',
                created_at INTEGER NOT NULL,
                pay_method TEXT DEFAULT 'upi_gmail',
                utr TEXT,
                utr_submitted_at INTEGER,
                paid_at INTEGER
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS payment_utrs (
                utr TEXT PRIMARY KEY,
                order_id TEXT NOT NULL,
                user_id TEXT NOT NULL,
                amount INTEGER NOT NULL,
                received_amount REAL,
                paid_at INTEGER,
                credited_at INTEGER NOT NULL
            )
        """)
        conn.commit()
        cur.close()
        conn.close()

    def _one(self, sql, params=()):
        conn = self.h.get_db()
        cur = conn.cursor()
        cur.execute(sql, params)
        row = cur.fetchone()
        cur.close()
        conn.close()
        return row

    def _run(self, sql, params=()):
        conn = self.h.get_db()
        cur = conn.cursor()
        cur.execute(sql, params)
        conn.commit()
        cur.close()
        conn.close()

    def create_order(self, user_id: str, amount: int):
        amount = int(amount)
        if not (self.cfg.min_amount <= amount <= self.cfg.max_amount):
            return None, "bad_amount", ""
        oid = new_order_id()
        now = epoch_now()
        try:
            self._run(
                "INSERT INTO pending_payments (user_id, order_id, amount, status, created_at, pay_method) VALUES (?,?,?,'pending',?,'upi_gmail')",
                (user_id, oid, amount, now),
            )
        except Exception as e:
            log.error(f"DB error: {e}")
            return None, "db_error", ""

        upi_uri = (
            f"upi://pay?pa={self.cfg.upi_id}"
            f"&pn={urllib.parse.quote(self.cfg.store_name)}"
            f"&am={amount}.00&cu=INR&tn={oid}"
        )
        return oid, "", upi_uri

    def _fb_get_json(self, path: str):
        url = f"{FIREBASE_DB_URL}{path}"
        req = urllib.request.Request(url, method="GET")
        with urllib.request.urlopen(req, timeout=10) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def _fb_put_json(self, path: str, payload):
        url = f"{FIREBASE_DB_URL}{path}"
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json"},
            method="PUT",
        )
        with urllib.request.urlopen(req, timeout=10):
            pass

    def _fb_post_json(self, path: str, payload):
        url = f"{FIREBASE_DB_URL}{path}"
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=10):
            pass

    def _credit_firebase_and_referral(self, uid: str, amount: int, order_id: str, utr: str):
        cur_bal_raw = self._fb_get_json(f"/users/{uid}/balance.json")
        cur_bal = float(cur_bal_raw) if isinstance(cur_bal_raw, (int, float)) else 0.0
        new_bal = round(cur_bal + amount, 2)
        self._fb_put_json(f"/users/{uid}/balance.json", new_bal)

        self._fb_post_json(f"/deposits/{uid}.json", {
            "type": "Instant Deposit",
            "amount": amount,
            "utr": utr,
            "order_id": order_id,
            "status": "Success",
            "timestamp": epoch_now() * 1000,
        })

        # 10% referral commission if referrerUid exists
        referrer_uid = self._fb_get_json(f"/users/{uid}/referrerUid.json")
        if referrer_uid:
            commission = round(amount * self.cfg.referral_commission_rate, 2)
            ref_bal_raw = self._fb_get_json(f"/users/{referrer_uid}/balance.json")
            ref_bal = float(ref_bal_raw) if isinstance(ref_bal_raw, (int, float)) else 0.0
            self._fb_put_json(f"/users/{referrer_uid}/balance.json", round(ref_bal + commission, 2))

            team_comm_raw = self._fb_get_json(f"/users/{referrer_uid}/team/{uid}/commission.json")
            team_comm = float(team_comm_raw) if isinstance(team_comm_raw, (int, float)) else 0.0
            self._fb_put_json(f"/users/{referrer_uid}/team/{uid}/commission.json", round(team_comm + commission, 2))

    def verify_order_instantly(self, order_id: str) -> str:
        row = self._one("SELECT * FROM pending_payments WHERE order_id=?", (order_id,))
        if not row or not row["utr"]:
            return "skip"

        status, emails, _ = self.mail.search_utr(row["utr"])
        if status != "ok":
            return "error"

        exp_paise = int(row["amount"]) * 100
        for em in emails:
            if em["utr_match"]:
                if em["amount_paise"] == exp_paise:
                    self.credit(order_id, row["utr"], exp_paise, em["paid_at"])
                    return "credited"
                return "rejected"
        return "not_found"

    def credit(self, order_id: str, utr: str, received_paise: int, paid_at: int):
        conn = self.h.get_db()
        cur = conn.cursor()
        try:
            cur.execute("BEGIN IMMEDIATE")
            cur.execute("SELECT * FROM pending_payments WHERE order_id=?", (order_id,))
            row = cur.fetchone()
            if not row or row["status"] == "success":
                conn.rollback()
                return
            uid = row["user_id"]
            amount = int(row["amount"])

            cur.execute(
                "INSERT OR IGNORE INTO payment_utrs (utr, order_id, user_id, amount, received_amount, paid_at, credited_at) VALUES (?,?,?,?,?,?,?)",
                (utr, order_id, uid, amount, received_paise / 100.0, paid_at, epoch_now()),
            )
            cur.execute("UPDATE pending_payments SET status='success', paid_at=? WHERE order_id=?", (paid_at, order_id))
            conn.commit()
            self._credit_firebase_and_referral(uid, amount, order_id, utr)
        except Exception as e:
            conn.rollback()
            log.error(f"Credit failed: {e}")
        finally:
            cur.close()
            conn.close()

    def submit_utr(self, user_id: str, order_id: str, raw_utr: str):
        utr = normalize_utr(raw_utr)
        if not utr:
            return False, "invalid_utr"

        row = self._one("SELECT * FROM pending_payments WHERE order_id=? AND user_id=?", (order_id, user_id))
        if not row or row["status"] not in ("pending", "expired"):
            return False, "order_inactive"

        dup = self._one("SELECT 1 FROM payment_utrs WHERE UPPER(utr)=?", (utr.upper(),))
        if dup:
            return False, "duplicate_utr"

        self._run(
            "UPDATE pending_payments SET utr=?, utr_submitted_at=?, status='pending' WHERE order_id=?",
            (utr, epoch_now(), order_id),
        )

        for _ in range(2):
            res = self.verify_order_instantly(order_id)
            if res == "credited":
                return True, "credited"
            if res in ("rejected", "duplicate_utr"):
                return False, res
            time.sleep(2)

        return False, "email_not_found_timeout"


ST_CFG = Config(
    gmail_address=os.getenv("GMAIL_ADDRESS", Config.gmail_address),
    gmail_app_password=os.getenv("GMAIL_APP_PASSWORD", Config.gmail_app_password),
    upi_id=os.getenv("UPI_ID", Config.upi_id),
)
gateway = SamsungTradesGateway(ST_CFG, Hooks(get_db=get_db))


@app.route("/api/create_order", methods=["POST"])
def api_create_order():
    data = request.json or {}
    uid = data.get("uid")
    amount = data.get("amount")
    if not uid or amount is None:
        return jsonify({"success": False, "error": "Missing uid or amount"})
    oid, err, upi_uri = gateway.create_order(uid, int(amount))
    if oid:
        return jsonify({"success": True, "order_id": oid, "upi_uri": upi_uri})
    return jsonify({"success": False, "error": err or "Failed to create order"})


@app.route("/api/submit_utr", methods=["POST"])
def api_submit_utr():
    data = request.json or {}
    uid = data.get("uid")
    order_id = data.get("order_id")
    utr = data.get("utr")
    if not uid or not order_id or not utr:
        return jsonify({"success": False, "error": "Missing parameters"})
    ok, err = gateway.submit_utr(uid, order_id, utr)
    if ok:
        return jsonify({"success": True})
    return jsonify({"success": False, "error": err})


if __name__ == "__main__":
    gateway.init()
    port = int(os.getenv("PORT", 5000))
    print(f"SAMSUNG TRADES Gateway Server Started on port {port}...")
    app.run(host="0.0.0.0", port=port, debug=False)
