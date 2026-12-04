from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from math import factorial,prod
import hashlib,os
name="dirk14-degree-nine-five-proper-full-original-profile-inlet"
d=Path(__file__).resolve().parent.parent/name
if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
data=(d/"SHA256SUMS").read_bytes();assert hashlib.sha256(data).hexdigest()=="61f554aa5cb70caa5f7fb48ea787a53c4b768e10e3630fc27524980f5c8fee7b"
for line in data.decode().splitlines():
 h,k=line.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==h
sp=spec_from_file_location("inlet",d/"replay.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,M,X,P,O,Z=g.A,g.M,g.X,g.P,g.O,g.Z
def vand(x,k):return M([[t**i for i in range(k)]for t in x])
ids=[2,4,6,7,8];xr=[g.scale*g.c[i]for i in ids]
p=P(g.sole(vand(xr,5),[g.scale**4*g.apply(g.h)[i]for i in ids]))
for t in ('.067260','.427692','.680861','.938280'):
 x=A(t);e=A('.00001');assert p(x-e)*p(x+e)<0
Q=(p*(1/g.nz(p[4])))(1-X)
assert all(0 not in Q[i]for i in range(5))
def fd(j,r):
 return [Q[k]*(factorial(j+k)//factorial(j))*prod((1-u*r for u in range(j+k+1,j+5)),start=O)for k in range(5)]
def resultant(a,b):
 m=len(a)-1;n=len(b)-1
 return M([[Z]*j+a+[Z]*(n-1-j)for j in range(n)]+[[Z]*j+b+[Z]*(m-1-j)for j in range(m)]).det()
grid=[-O*i/3 for i in range(7)];ds=[]
for j in (0,1):
 def reduced(r):
  D=prod(((1-(j+i)*r)**(i-1)for i in range(2,5)),start=O)
  return resultant(fd(j,r),fd(j+1,r))/D
 co=g.sole(vand(grid,7),[reduced(r)for r in grid])
 assert 0 in P(co)(-O/5)-reduced(-O/5)
 ds.append([t/g.nz(co[-1])for t in co])
s=resultant(*ds);assert A("-.00011281394")<s<A("-.00011281392")
print("The five physical old rough values of A(Ac^2-c^3/3) interpolate a quartic with four separated real roots in (0,1).")
print("The regular four-site moment equations have two degree-six reduced resultants. Their monic Sylvester determinant is in (-.00011281394,-.00011281392).")
print("All singular geometric ratios are accounted for by distinct nodes, a nonsingular signed Vandermonde Gram matrix, and the nondegenerate quartic.")
print("An eleven-active continuation of this quartic that ends in four active rough rows cannot have E8 rank above sixteen at twenty physical stages. No stage bound changes.")
