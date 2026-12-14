"""Reuse the exact order-17 design routines with this packet's own PAY."""
from hashlib import sha256
from pathlib import Path

_common_file = Path(__file__).resolve().parent.parent / "order-17-factorial-51" / "design17.py"
_common_bytes = _common_file.read_bytes()
if sha256(_common_bytes).hexdigest() != "05f7ee6518502021b05cbbd27667029ac27b27b6f6db42bab8ef14bfbe78540e":
    raise RuntimeError(f"Unexpected order-17 design source: {_common_file}")

# design19 changes PAY; the functions must use this module's live globals.
exec(compile(_common_bytes, str(_common_file), "exec"), globals())
del _common_file, _common_bytes
