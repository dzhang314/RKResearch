#!/usr/bin/env python3
"""Checkout entry point for the archived standalone ERK13 projection replay."""

from hashlib import sha256 as _sha256
from pathlib import Path as _Path

_checker = (_Path(__file__).resolve().parents[1] / "positive-pencil" / "inputs"
            / "check_pencil_projection.py")
_source = _checker.read_bytes()
if _sha256(_source).hexdigest() != "2c9d21fb566a43de8958edbe6d32cbcca61064984c20bd0208fde76d6271fbe9":
    raise RuntimeError(f"unexpected SHA-256 for {_checker}")

exec(compile(_source, __file__, "exec"), globals())
