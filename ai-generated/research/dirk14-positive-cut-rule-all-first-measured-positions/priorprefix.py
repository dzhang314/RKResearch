from pathlib import Path
import hashlib,sys
p=Path(__file__).resolve().parents[1]/'dirk14-positive-cut-rule-real-four-rough-prefix'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='70b28a33bfbe078b1e03ee1917724f32353fbd1f019b3dbe9b22fd59ca6145bf'
for ln in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from prefix import *
