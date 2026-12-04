from pathlib import Path
import sys,hashlib
d=Path(__file__).resolve().parents[1]/'dirk14-virtual-quartic-cut-real-order-twelve'
assert hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()=='50c1b4b58005cbc586c0febfb2f430272fa10040f5b1c3d0dea00d1fa4dfd968'
for ln in (d/'SHA256SUMS').read_text().splitlines():
    dg,f=ln.split();assert hashlib.sha256((d/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(d))
from base import *
