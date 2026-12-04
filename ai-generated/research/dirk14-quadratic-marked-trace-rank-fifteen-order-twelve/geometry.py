from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import os,hashlib
old=Path(__file__).resolve().parent.parent/'dirk14-fourteen-mark-real-rank-sixteen-order-eleven'
if not old.exists():old=Path(os.environ['RK_RESEARCH_DIR'])/old.name
content=(old/'SHA256SUMS').read_bytes()
assert hashlib.sha256(content).hexdigest()=='c25bbbd88efa95cb22168db035d3e51fc961d761ae3945272415cbb5319a5c62'
for ln in content.decode().splitlines():
 hh,fn=ln.split();assert hashlib.sha256((old/fn).read_bytes()).hexdigest()==hh
sp=spec_from_file_location('pinned_inlet_for_quadratic',old/'solve.py');base=module_from_spec(sp);sp.loader.exec_module(base)
g,leg,A,M,P,O,Z,X=base.g,base.leg,base.A,base.M,base.P,base.O,base.Z,base.X
dot,nz,sole=g.dot,g.nz,g.sole
s,p,R=g.s,g.pr,g.R
def cross(x,y):return [x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3]for i in range(3)]
co=cross([v(Z)for v in leg[6:9]],[v(s)for v in leg[6:9]])
T0=sum((j*q for j,q in zip(co,leg[6:9])),P([]))*(O/nz(co[-1]))
def near(p,v,r,n):
 l,u=A(str(v-r)),A(str(v+r))
 def sgn(a):return 1 if a>0 else -1 if a<0 else 0
 sl=sgn(p(l));assert sgn(p(u))*sl==-1
 for j in range(n):
  m=((l+u)/2).mid();q=sgn(p(m))
  if not q:break
  if sl==q:l=m
  else:u=m
 b=((l+u)/2).mid()+A(0,(u-l).upper())
 assert l in b and u in b and 0 in p(b) and abs(b).rad()<A('1e-45')
 return b
rr=[Z]+[near(T0,v,.00001,340)for v in (.0632582,.20137665,.38998702,.59647076,.78516587)]+[s,near(T0,.99041751,.00001,340)]
assert all(0 in T0(t)for t in rr)
h0=[g.I(divmod(T0,X-z)[0])for z in rr]
S1=P(sole(g.vand(g.xr,5),[T0(x)/nz(g.f[i])for x,i in zip(g.xr,g.ids)]))
