from pathlib import Path
import hashlib,sys,os
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
prior=base/'dirk14-single-defect-sixteen-mark-real-order-twelve'
assert hashlib.sha256((prior/'SHA256SUMS').read_bytes()).hexdigest()=='16ca54e4366b94ca507b27e327910feeddd936f634fe4b9c18b10c634ea3478e'
for line in (prior/'SHA256SUMS').read_text().splitlines():
 h,n=line.split();assert hashlib.sha256((prior/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prior))
from geometry import P,A,X,O,Z,M,sole,fit0,hull0,nz,u,K3,Ps,Qs,B,JP,oldmark,EE,WW,ctx,dot
def bracket(p,x,d,n):
 a=A(x)-A(d);b=A(x)+A(d);sg=p(a)>0;assert (p(a)>0 and p(b)<0)or(p(a)<0 and p(b)>0)
 for _ in range(n):
  m=(a+b).mid()/2;v=p(m)
  if 0 in v:break
  if (v>0)==sg:a=m
  else:b=m
 return a.union(b)
