from pathlib import Path
import sys,hashlib
p=Path(__file__).resolve().parents[1]/'dirk14-three-rough-measured-cut-front-real-order-twelve'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='2e538ed49d40a0df473e9dcce9d15a43f796d470afc995cd1b0f8f95d28af61f'
for ln in (p/'SHA256SUMS').read_text().splitlines():
 dg,f=ln.split();assert hashlib.sha256((p/f).read_bytes()).hexdigest()==dg
sys.path.insert(0,str(p))
from front import *
