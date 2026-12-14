"""Use the pinned exact integer receipt utility without copying its arithmetic."""
from hashlib import sha256 as _receipt_sha256
from os import getenv as _receipt_getenv
from pathlib import Path as _ReceiptPath

_receipt_path = _ReceiptPath(__file__).resolve().parents[1] / "order-12-factorial-25" / "receipt_arithmetic.py"
if not _receipt_path.is_file() and (_receipt_override := _receipt_getenv("RK_RECEIPT_ARITHMETIC_FILE")):
    _receipt_path = _ReceiptPath(_receipt_override)
try:
    _receipt_source = _receipt_path.read_bytes()
except FileNotFoundError as _receipt_error:
    raise FileNotFoundError("Shared receipt utility missing; set RK_RECEIPT_ARITHMETIC_FILE to its exact source") from _receipt_error
if _receipt_sha256(_receipt_source).hexdigest() != "d01c8df19abe1deba54160afc9f63ea0d997af97f4901607d450db7f4b959f16":
    raise RuntimeError(f"Unexpected receipt utility bytes: {_receipt_path}")
exec(compile(_receipt_source, str(_receipt_path), "exec"), globals())
del _receipt_path, _receipt_source
