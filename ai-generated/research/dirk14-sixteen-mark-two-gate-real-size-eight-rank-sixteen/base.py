from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
src=base/'dirk14-single-defect-sixteen-mark-real-order-twelve'
assert hashlib.sha256((src/'SHA256SUMS').read_bytes()).hexdigest()=='16ca54e4366b94ca507b27e327910feeddd936f634fe4b9c18b10c634ea3478e'
for ent in (src/'SHA256SUMS').read_text().splitlines():
 dig,p=ent.split();assert hashlib.sha256((src/p).read_bytes()).hexdigest()==dig
sys.path.insert(0,str(src))
from geometry import *
