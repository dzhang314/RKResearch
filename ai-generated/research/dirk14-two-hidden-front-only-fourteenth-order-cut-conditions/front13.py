from pathlib import Path
import sys,hashlib
p=Path(__file__).resolve().parents[1]/'dirk14-two-hidden-causal-moment-real-order-thirteen'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='6fc8d7d034041bac70a2cedbafd60984e9516276bf81e08e0842e8b69b8872d6'
for line in (p/'SHA256SUMS').read_text().splitlines():
 d,f=line.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==d
sys.path.insert(0,str(p))
from fourgeo import *
from tableau import tailinputs
