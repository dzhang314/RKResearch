from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-two-hidden-front-only-fourteenth-order-cut-conditions'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='1f3e568331cb159ae08fff982c23f97b8d5c6c0ac5ffe6ca8ec167e08f019b64'
for line in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=line.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from front13 import *
from tableau import determinant
