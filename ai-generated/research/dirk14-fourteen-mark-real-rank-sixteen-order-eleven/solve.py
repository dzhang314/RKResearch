import os
from pathlib import Path
base=Path(__file__).resolve().parent.parent/'dirk14-eleven-active-rough-weight-physical-order-eleven'
if not base.exists():base=Path(os.environ['RK_RESEARCH_DIR'])/base.name
import hashlib,types
manifest=(base/'SHA256SUMS').read_bytes()
assert hashlib.sha256(manifest).hexdigest()=='80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed'
for line in manifest.decode().splitlines():
 hh,fn=line.split()
 assert hashlib.sha256((base/fn).read_bytes()).hexdigest()==hh
geometry=(base/'geometry.py').read_text()
for old,new in [('t,.0001,278','t,.0001,330'),('".73340",210','".73340",255'),('t,.001,140','t,.001,217'),('t,.00001,122','t,.00001,177')]:
 assert geometry.count(old)==1
 geometry=geometry.replace(old,new)
g=types.ModuleType('old_11_mark_geometry');g.__file__=str(base/'geometry.py')
exec(compile(geometry,g.__file__,'exec'),g.__dict__)
P,A,M,O,Z,X=g.P,g.A,g.M,g.O,g.Z,g.X
XX=2*X-1;leg=[P([O]),XX]
for j in range(1,13):leg.append(((2*j+1)*XX*leg[j]-j*leg[j-1])*(O/(j+1)))
ids=[i for i in range(20)if i not in (1,3)]
basevar={('c',i):z for i,z in enumerate(g.c)}|{('b',i):z for i,z in enumerate(g.w)}|{('f',i):100*z for i,z in enumerate(g.f)}
keys=[('b',i)for i in ids if i not in (2,4,12,17)]+[('c',i)for i in range(9,19)]+[('f',i)for i in [*range(14,20),10,11]]
def full(u,kk,par):
 x=basevar|dict(zip(kk,u));x['f',9]=par
 return [[x[t,i]for i in range(20)]for t in ('c','b','f')]
def vals(u,kk,par,only=False):
 c,w,f=full(u,kk,par)
 lk=[[q(z)for q in leg]for z in c];dk=[[v.derivative()(z)for v in leg]for z in c]
 vp=[];rows=[]
 for n in range(4):
  for k in range(14-4*n):
   vp.append([sum((w[i]*f[i]**n*lk[i][k]for i in ids),Z)-int(n==0 and k==0)])
   if only:continue
   rows.append([(f[i]**n*lk[i][k]if t=='b' else w[i]*f[i]**n*dk[i][k]if t=='c' else n*w[i]*f[i]**(n-1)*lk[i][k]if n else Z)for t,i in kk])
 return M(vp),M(rows)if rows else None
def isolate(fn,kk,eps,rad):
 cen=[basevar[key].mid()for key in kk]
 for j in range(6):
  z,D=fn(cen,kk,eps);gain=D.solve(z)
  cen=[(t-u[0]).mid()for t,u in zip(cen,gain.tolist())]
 delta=A(0,A(rad));box=[x+delta for x in cen]
 z,D=fn(cen,kk,eps);_,Dbox=fn(box,kk,eps);iv=D.inv()
 lip=M([[int(i==j)for i in range(len(kk))]for j in range(len(kk))])-iv*Dbox
 rho=max(sum((abs(x).upper()for x in row),Z).upper()for row in lip.tolist())
 eta=max(abs(x[0]).upper()for x in (iv*z).tolist())
 assert eta<A('6e-51') and rho<A('5e-37') and eta+rho*A(rad)<A(rad)
 print('finite geometry: radius 1e-49, displacement <6e-51, Lipschitz constant <5e-37')
 return box
