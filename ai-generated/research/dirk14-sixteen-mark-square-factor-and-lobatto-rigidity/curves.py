from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
p=base/'dirk14-unmarked-terminal-seven-scalar-four-marked-primitive-lift'
assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()=='112c03c3decf727758405f5ec39db869ce7a877f2b0bb04320b355344be42c36'
for ent in (p/'SHA256SUMS').read_text().splitlines():
 h,n=ent.split();assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
import qgeo as old
from ugeo import *
def curve(sc):
 m=X*(X-sc)*(X-O);p,rm=divmod(T0,m)
 assert all(0 in z and abs(z)<A('1e-155')for z in rm.coeffs())
 rr=[(1-u)*sc,u*sc,sc];fz=[oldmark[j]*sc**4 for j in (2,3,4)]
 q=fit0(rr,[p(t)/z for t,z in zip(rr,fz)])
 return p,q

