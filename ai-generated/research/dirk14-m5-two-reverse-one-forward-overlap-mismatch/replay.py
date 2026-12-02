#!/usr/bin/env python3
"""Rerun the exact fixed arithmetic used by the nonlocal cubic transfer."""
from hashlib import sha256
from pathlib import Path
import runpy
ROOT = Path(__file__).resolve().parent.parent
SRC = {
    "dirk14-m5-corefree-cubic-hiding": "0553f5d2cee7db06744e0aa3981ec29072871d199a72e1464b0d540ff31c2c74",
    "dirk14-m5-two-reverse-zero-forward-exclusion": "4ad071646ac0f56565913673916c38961002b64836274923ed6d805d5ea8e53b",
}
for name,d in SRC.items():
    f=ROOT/name/"replay.py"
    assert sha256(f.read_bytes()).hexdigest()==d, f
    runpy.run_path(str(f),run_name="__main__")
