from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import hashlib,os
def pin(name,digest):
 d=Path(__file__).resolve().parent.parent/name
 if not d.exists():d=Path(os.environ["RK_RESEARCH_DIR"])/name
 manifest=(d/"SHA256SUMS").read_bytes();assert hashlib.sha256(manifest).hexdigest()==digest
 for ln in manifest.decode().splitlines():
  h,k=ln.split();assert hashlib.sha256((d/k).read_bytes()).hexdigest()==h
 return d
pin("dirk14-eleven-active-quartic-four-row-tail-rank-barrier","57a18bf44460c7b3c9a8f73a9161aa027a4ba38147f777faae51b62ac6708973")
d=pin("dirk14-eleven-active-rough-weight-physical-order-eleven","80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed")
sp=spec_from_file_location("geometry",d/"geometry.py");g=module_from_spec(sp);sp.loader.exec_module(g)
A,M,P,X,O,Z=g.A,g.M,g.P,g.X,g.O,g.Z
pi=g.pm(1-X);pol=P([pi[k]/((k+1)*(k+2))for k in range(5)])
thetas=[g.near(pol,t,.0001,140)for t in (.26072638,1.19452943)]
q=divmod(pol,(X-thetas[0])*(X-thetas[1]))[0]
assert q[1]**2-4*q[2]*q[0]<A("-.00015")
def det3(rows):
 a,b,c=rows
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def res(a,b):
 m=len(a)-1;n=len(b)-1
 return M([[Z]*j+a+[Z]*(n-1-j)for j in range(n)]+[[Z]*j+b+[Z]*(m-1-j)for j in range(m)]).det()
for i,th in enumerate(thetas):
 pp=pi(th*X);d=g.I(pp)/g.nz(pp(O));m=[O/(j+1)-d for j in range(6)]
 mat=M([m[k:k+3]for k in range(3)]);g.nz(mat.det());J=P(g.sole(mat,[-v for v in m[3:]])+[O])
 roots=[(1-r)/th for r in g.rts]
 Ds=[sum((r**k*divmod(pp,X-r)[0]*(1/g.nz(pp.derivative()(r)*J(r)))for r in roots),P([]))for k in range(6)]
 rows=[[Ds[j+1]-Ds[j],Ds[j+2]-Ds[j+1],Ds[j+2]*(O/(j+2))-Ds[j+1]*(O/(j+1))]for j in range(4)]
 reduced=[]
 for k in (0,1):
  q,rem=divmod(det3(rows[k:k+3]),pp)
  assert all(0 in t for t in rem.coeffs()) and 0 in q[5]
  reduced.append([q[j]/g.nz(q[4])for j in range(5)])
 v=res(*reduced)
 if i==0:assert A("-2.557e8")<v<A("-2.555e8")
 else:assert A("-1.225e-9")<v<A("-1.223e-9")
print("The isolated measured coordinate forces exactly two nonzero real clock distances from the endpoint: (.26072,.26074) or (1.19452,1.19454).")
print("Each distance determines a unique three-site Gaussian cubic. The independent four-rough-stage mode yields two reduced quartics with nonzero monic resultants, in (-2.557e8,-2.555e8) and (-1.225e-9,-1.223e-9), respectively.")
print("Exactly one live measured stage among the final five of this rank-seventeen eleven-rough-support chart forces c=1 and an identically zero column; it may be moved to the final physical position.")
print("No global width, distinct-node endpoint existence, or complete rank-sixteen analysis is asserted.")
