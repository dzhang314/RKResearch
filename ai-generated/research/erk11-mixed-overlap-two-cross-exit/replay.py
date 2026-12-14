"""Compatibility entry point for the sealed single-file ERK11 replay."""

from hashlib import sha256 as _sha256
from pathlib import Path as _Path

_canonical = _Path(__file__).resolve().with_name("replay_cleared_standalone.py")
_source = _canonical.read_bytes()
if _sha256(_source).hexdigest() != "abab97dafed76cb7fca44d62febbc827b720a80188906c981f7e8c916bb52034":
    raise RuntimeError(f"Unexpected SHA-256 for {_canonical.name}")

exec(compile(_source, __file__, "exec"), globals())
