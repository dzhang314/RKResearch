"""Actual three original equations for a true second fifth recipient."""
from pathlib import Path
from hashlib import sha256
import os,sys
b=Path(os.environ.get("RK_SHIFTED_FIFTH",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-shifted-fifth")))
assert sha256((b/"MANIFEST.sha256").read_bytes()).hexdigest()=="7d14b3f7528deb03f14a63c3195b2c5ecfb99404891900a6d257442116b28c15"
for l in (b/"MANIFEST.sha256").read_text().splitlines():
    h,k=l.split()
    assert sha256((b/k).read_bytes()).hexdigest()==h
sys.path.insert(0,str(b))
from shifted_fifth import matrix,ar,solve,det
from shifted_mesh import fr
from shifted_scale import pquint,phys

def data(F,u,p,v,sqrt):
 s,t,h=F(2,5),F(107,100),F(13,20)
 o,z=F(1),F(0)
 mul,lp,nd,ev,ip,J,dv=ar(F)
 f,ls,lg=fr(h,s)
 jg=lambda y:f(y)[0]-s*f(y)[1]
 bb=[lg(u)*jg(o)/jg(u),ls(u)*jg(s)/jg(u)]
 md=[(bb[0]*f(u)[1]-lg(u)*f(o)[1])/(s*(s-1)),(bb[1]*f(u)[1]-ls(u)*f(s)[1])/(s*(s-1))]
 H0=(s-h)/(1-h)
 Q=lp([z,bb[0]*f(u)[2]-lg(u)*f(o)[2],bb[1]*f(u)[2]-ls(u)*f(s)[2]],mul(md,[H0,-s]),-o)
 def quadroot(A):
  U=A[1]*A[1]-4*A[0]*A[2]
  return (-A[1]-sqrt(U))/(2*A[2])
 al=quadroot(Q);be=ev(bb,al)
 def nV(y,b):
  D=y*(y-1)
  return [y*D,D,(y-h)/((1-h)*b)-y]
 tv=[lg(t)*v+ls(t)*al*w for v,w in zip(f(o),f(s))]
 ga=det([nV(s,al),nV(u,be),tv])/det([nV(s,al),nV(u,be),f(t)])
 A,D,E=matrix(F,s,u,t,h,al,be,ga)
 dvd=[]
 for d in (z,z,o,s,u,t):
  dvd.append(ev(A,d));A=dv(A,d)
 r=quadroot(A[:3])
 dr=ev(E[0],r)/ev(D[0],r)
 pf,nu=pquint(F,s,u,t,r,[al,be,ga,dr])
 W=phys(F,p,nu)
 y=[o,s,u,t,r]
 Hs=[(y0-h)/((1-h)*a)for y0,a in zip(y,[o,al,be,ga,dr])]
 C=[]
 for x,w in zip(y[1:],Hs[1:]):
  d=x*(x-1)
  C.append([x*d,d,w-x,x*x*d,(x-1)*w])
 M=[list(v)for v in zip(*C)]
 L=solve([list(c)for c in zip(*M[:4])],M[4])
 f4=[z,z,L[1]/2+L[2]/2,L[0]/3-L[1]/3,-L[0]/4+L[3]/4,-L[3]/5]
 integ=mul(nd([z,o]),[v/p**i for i,v in enumerate(f4)])
 eq=[ev(pf,p),ev(W,v),J(mul(integ,dv(W,v)))]
 return eq,dict(Y=y,co=[o,al,be,ga,dr],h=h,W=W,nu=nu,F=f4,integrand=integ,dvd=dvd,A=A,piv=det(M[:4]),
                prefix=J(mul(integ,W)))
