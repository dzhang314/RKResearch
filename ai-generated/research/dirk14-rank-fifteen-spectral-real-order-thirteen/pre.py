from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
d=base/'dirk14-fifteen-mark-rank-drop-two-control-criterion'
assert hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()=='36aece05780a51a54ba96b2c0c0d64873fafb81b895e84341d1e6b0d1ee2c1af'
for entry in (d/'SHA256SUMS').read_text().splitlines():
 h,n=entry.split();assert hashlib.sha256((d/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(d))
from derivatives import *
from basis15 import Ps,Qs,B,K3,JP,EE,WW,dot,h2,oldmark
from numbers14 import bracket
