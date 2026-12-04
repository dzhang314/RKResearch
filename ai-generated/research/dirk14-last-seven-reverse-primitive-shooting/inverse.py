"""Seven-site reverse geometry. Coordinates x below are y=1-c."""
from pathlib import Path
import os,sys,hashlib
old=Path(__file__).resolve().parent.parent/'dirk14-terminal-compatible-quadratic-three-control-chart'
if not old.exists():old=Path(os.environ['RK_RESEARCH_DIR'])/old.name
mf=(old/'SHA256SUMS').read_bytes()
assert hashlib.sha256(mf).hexdigest()=='3147523f7c6a0578b74f65d8cc0ec24129fc3ce0e874321e5f37d4f5a96532a9'
for line in mf.decode().splitlines():
 h,f=line.split();assert hashlib.sha256((old/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(old))
import tableau as T
from tableau import A,P,M,O,Z,X,sole,nz,dot

def pcompose(q,r):
 out=P([])
 for t in reversed(q.coeffs()):out=out*r+t
 return out
def hull(xs):
 p=P([O])
 for t in xs:p*=X-t
 return p
def vanish(v):
 assert 0 in v and abs(v)<A('1e-24'),v
def trim(q,g):
 d,r=divmod(q,g)
 for a in r.coeffs():vanish(a)
 return d
def mat(p,x):return M([[q(z)for q in p]for z in x])
def fit(Xs,ys):return P(sole(mat([X**j for j in range(len(Xs))],Xs),ys))
def rev(c,w,f,H):
 ys=[1-x for x in c[-8:]];ff=f[-8:];hh=H[-8:]
 marks=[[z,h,t*h]for z,h,t in zip(ff,hh,ys)];sel=[[z,t*z,h,t*h,t*t*h]for z,h,t in zip(ff,hh,ys)]
 Ps=[fit(ys[-5:],[a[j]for a in marks[-5:]])for j in range(3)]
 sm=M(sel[-5:]);nz(sm.det())
 co=[sole(sm,[p.integral()(t)for t in ys[-5:]])for p in Ps]
 U=[[b-q(t)for b,q in zip(row,Ps)]for t,row in zip(ys[:3],marks[:3])]
 V=[[p.integral()(t)-dot(v,row)for p,v in zip(Ps,co)]for t,row in zip(ys[:3],sel[:3])]
 return ys,Ps,co,U,V,sm

def inverse(last5):
 # Last five sites are weighted and all rough, including the endpoint.
 ys,ff=zip(*last5);ys=list(ys);K=pcompose(T.T4,1-X);a=K(Z)/nz(ff[-1])
 h=[K(y)-a*z for y,z in zip(ys,ff)];hh=[[z,t*z,v,t*v,t*t*v]for t,z,v in zip(ys,ff,h)]
 MH=M(hh);nz(MH.det());B=hull(ys)
 Pf=fit(ys,list(ff));Ph=fit(ys,h);P3=fit(ys,[t*v for t,v in zip(ys,h)])
 for cf in (K-(Ph+a*Pf)).coeffs():vanish(cf)
 def pol(p):
  q=sole(MH,[p.integral()(t)for t in ys]);return P(q[:2]),P(q[2:])
 Ak,Bk=pol(K);D=Ak-a*Bk;N=K.integral()-Bk*K;H=Ak*K-a*K.integral()
 for t,z,v in zip(ys,ff,h):
  nz(D(t));vanish(N(t)-D(t)*z);vanish(H(t)-D(t)*v)
 Us=[trim(N-Pf*D,B),trim(X*H-P3*D,B)]
 Vs=[]
 for p in (Pf,P3):
  S,V=pol(p);Vs.append(trim(p.integral()*D-S*N-V*H,B))
 S=Us[0]*Vs[1]-Us[1]*Vs[0]
 return D,N,H,Us,Vs,S
def trailing():
 rr=[T.rough(t)for t in T.newMid+list(T.tri)+[O]]
 return [(O-t,f)for t,b,f in rr[-5:]]
