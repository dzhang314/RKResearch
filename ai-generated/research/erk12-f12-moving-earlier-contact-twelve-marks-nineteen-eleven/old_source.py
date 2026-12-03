from hashlib import sha256
from pathlib import Path
import os,sys
n='erk12-f12-bad-x-regular-moving-high-head'
p=Path(__file__).resolve().parent.parent/n
if not p.is_dir():p=Path(os.environ['RK_RESEARCH_DIR'])/n
m=(p/'MANIFEST.sha256').read_bytes();assert sha256(m).hexdigest()=='03a7078417741c22322d1b2058b8aad0cb180e4f80371b45b4a70c39701c4bec'
for ln in m.decode().splitlines():
 h,name=ln.split();assert sha256((p/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
from bound import solve as old_solve
from gate import gate
from physical import build as old_physical, graft,multisets,size,dens
