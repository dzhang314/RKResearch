from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
def pinned(n,h):
 p=base/n;m=p/'SHA256SUMS'
 assert hashlib.sha256(m.read_bytes()).hexdigest()==h
 for row in m.read_text().splitlines():
  k,name=row.split();assert hashlib.sha256((p/name).read_bytes()).hexdigest()==k
 sys.path.insert(0,str(p))
pinned('dirk14-fifteen-marks-four-measured-real-order-thirteen','34abdf0d8690b640ec62db770b00341ce911809a33fc7ef47b09be8ed69a3197')
from forward import sc,mu,a,b,r9,r10
pinned('dirk14-fifteen-mark-lobatto-four-measured-collision-exclusion','b0e53729d417b0a87563c9a988b4f9b3e9ff68119624d1908499b8362f4b5f86')
from numbers14 import *
