#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import runpy
f=Path(__file__).resolve().parent.parent/"dirk14-m5-corefree-cubic-hiding"/"replay.py"
assert sha256(f.read_bytes()).hexdigest()=="0553f5d2cee7db06744e0aa3981ec29072871d199a72e1464b0d540ff31c2c74"
runpy.run_path(str(f),run_name="__main__")
