"""Pinned use of common exact-arithmetic and rooted-profile utilities."""
from pathlib import Path
from os import environ
from hashlib import sha256
import sys
root=Path(environ['RK_RESEARCH_DIR'])
prior=root/'erk12-seventeen-two-exception-nonunit-beta'
m=(prior/'MANIFEST.sha256').read_bytes()
assert sha256(m).hexdigest()=='f5ac164c9e287fb163c3b497253e9d55aa3205e0a015221517f63e7b286e23e5'
for ln in m.decode().splitlines():
    h,f=ln.split();assert sha256((prior/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prior))
from core import *
