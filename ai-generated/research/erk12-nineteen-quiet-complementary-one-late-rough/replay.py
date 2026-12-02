"""Exact cubic-algebra gates for the true rough outflow at physical 14."""
import importlib.util
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-packed-donors" / "replay.py")
spec = importlib.util.spec_from_file_location("packed_donors", source)
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)


class Alg:
    def __init__(self,p,poly):
        self.p=p
        c=list(map(lambda x:R.md(x,p),poly)); assert len(c)==4
        if not c[3]: raise ZeroDivisionError('Ca lead')
        self.red=[-a*pow(c[3],-1,p)%p for a in c[:3]]
    def coerce(self,x):
        if isinstance(x, E):
            assert x.A is self
            return x
        return E(self,(R.md(x,self.p),0,0))
    def elem(self,coeff):
        return E(self,tuple(x%self.p for x in coeff))

class E:
    def __init__(self,A,c):
        self.A=A; self.c=tuple(c)
    def __add__(self,y):
        y=self.A.coerce(y); return self.A.elem(a+b for a,b in zip(self.c,y.c))
    __radd__=__add__
    def __neg__(self): return self.A.elem(-a for a in self.c)
    def __sub__(self,y): return self+-self.A.coerce(y)
    def __rsub__(self,y): return self.A.coerce(y)+-self
    def __mul__(self,y):
        y=self.A.coerce(y); out=[0]*5
        for i,x in enumerate(self.c):
            for j,z in enumerate(y.c): out[i+j]+=x*z
        for i in (4,3):
            for j,a in enumerate(self.A.red): out[i-3+j]+=a*out[i]
        return self.A.elem(out[:3])
    __rmul__=__mul__
    def __truediv__(self,y): return self*self.A.coerce(y).inv()
    def __rtruediv__(self,y): return self.A.coerce(y)*self.inv()
    def mat(self):
        return [list(row) for row in zip(*[(self*self.A.elem(int(i==j) for i in range(3))).c for j in range(3)])]
    def inv(self):
        p=self.A.p
        M=[x+[int(i==0)] for i,x in enumerate(self.mat())]
        for i in range(3):
            j=next((j for j in range(i,3) if M[j][i]),None)
            if j is None: raise ZeroDivisionError(f'nonunit {self.c}')
            M[i],M[j]=M[j],M[i]
            M[i]=[x*pow(M[i][i],-1,p)%p for x in M[i]]
            for j in range(3):
                if i!=j:
                    h=M[j][i]; M[j]=[(a-h*b)%p for a,b in zip(M[j],M[i])]
        return self.A.elem(row[-1] for row in M)
    def norm(self): return R.det(self.mat(),self.A.p)

def gates(prime,xs):
 R.SPLITS[prime]=xs
 xs,card,f,u1=R.fixed(prime)
 w={z:R.unit(R.ev(R.J(card[z]),1),prime) for z in xs}
 jq={z:R.J(R.divlin(R.F,z)) for z in xs}
 def K(p,r,z): return R.ev(jq[z],r)/f[r]-R.ev(jq[z],p)/f[p]
 def contact(p,r,z): return u1(p,z)*K(p,r,z)/Q(R.unit(z*(z-p),prime))
 def one(p,a,b,c,d):
  zs=(a,b,c,d)
  y={z:1-z for z in zs}
  gamma=Q(2*y[d],3)
  r={z:w[z]*y[z] for z in zs}
  t={z:r[z]*(y[z]-gamma) for z in zs}
  det=R.unit(r[c]*t[d]-r[d]*t[c],prime)
  def solve(z1,z2): return ((z1*t[d]-z2*r[d])/det,(z2*r[c]-z1*t[c])/det)
  ca=R.interp(zs,[contact(p,a,z) for z in zs],prime)
  leader=R.unit(Q(b-p,R.unit(a-p,prime))*ca[3],prime)
  cb=R.interp((b,c,d),[contact(p,b,z)-leader*z**3 for z in (b,c,d)],prime)+[leader]
  alg=Alg(prime,ca)
  v=alg.elem([0,1,0])
  def ev(poly,x):
    out=alg.coerce(0)
    for coeff in reversed(poly): out=out*x+coeff
    return out
  def interp(nodes, vals, x):
    return sum(zv * prod((x-z)/(alg.coerce(n)-z) for k,z in enumerate(nodes) if k!=j)
               for j,(n,zv) in enumerate(zip(nodes,vals)))
  B=lambda x: (x-b)*(x-c)*(x-d)
  cbv=ev(cb,v)/B(v)
  dgp=R.derivative(R.divlin(R.D,p))
  u={z:(z-v)/R.unit(R.ev(dgp,z)*u1(p,z),prime) for z in zs}
  rf={z:w[z]*y[z]**2/2 for z in zs}
  qf={z:w[z]*y[z]**2*(y[z]-y[d])/3 for z in zs}
  G={d:-rf[d],c:w[c]*y[c]**2*(Q(y[c],y[d])-Q(3,2))}
  Wdc=w[c]*y[c]**2*(y[c]-y[d])/R.unit(w[d]*y[d]**2,prime)
  dc_gain=G[d]*Wdc/u[c]
  ac,ad=G[c]/u[c],G[d]/u[d]
  eps=(ad-ac)/(c-d)
  def ell(rho,x): return interp((c,d),[ac*(c-rho), ad*(d-rho)],alg.coerce(x))
  def T(rho):
    bc=(b-rho)
    gb=u[b]*ell(rho,b)
    cb0,db0=solve(rf[b]*bc+gb,qf[b]*bc)
    Vb=(G[c]*cb0+G[d]*db0)/u[b]
    jbt=f[b]*cbv*bc
    jct,jdt=solve(eps-r[b]*jbt,-t[b]*jbt)
    return (Vb/Q((b-c)*(b-d)) - dc_gain*(rho-b)/Q((c-b)*(c-d))
            - gb*f[b]*cbv -G[c]*jct-G[d]*jdt)
  T0=T(alg.coerce(0)); S=T(alg.coerce(1))-T0
  assert T(alg.coerce(2)).c==(T0+2*S).c
  rho=-T0/S
  sig={z:u[z]/(z-rho) for z in zs}
  ellrho=ell(rho,rho)
  assert ellrho.norm()
  G[a]=sig[a]*ell(rho,a); G[b]=sig[b]*ell(rho,b)
  Wcb,Wdb=solve(rf[b]+G[b], qf[b])
  Vb=(G[c]*Wcb+G[d]*Wdb)/sig[b]
  Vc=G[d]*Wdc/sig[c]
  V=lambda x: interp((b,c,d),[Vb,Vc,alg.coerce(0)],alg.coerce(x))
  Jb=-f[b]*cbv*B(rho)
  Jc,Jd=solve(ellrho-r[b]*Jb,-t[b]*Jb)
  assert (V(rho)-G[b]*Jb-G[c]*Jc-G[d]*Jd).c == (0,0,0)
  Pba=-((a-rho)*ev(cb,alg.coerce(a))+(rho-v)*cbv*B(a))/(a-v)
  Wba=f[b]*(sig[a]*Pba+K(p,b,a)/R.unit(R.ev(R.derivative(R.F),a),prime))
  Wca,Wda=solve(rf[a]+G[a]-r[b]*Wba,qf[a]-t[b]*Wba)
  rough_tap=(sig[a]*V(a)-G[b]*Wba-G[c]*Wca-G[d]*Wda)/ellrho
  V3b=sig[c]*Vc*Wcb/sig[b]
  V3rho=sig[b]*Vb*Jb+sig[c]*Vc*Jc
  le=interp((b,c,d,rho),[V3b,alg.coerce(0),alg.coerce(0),V3rho],alg.coerce(a))
  resid=sig[a]*le-sig[b]*Vb*Wba-sig[c]*Vc*Wca-V(rho)*rough_tap
  ans=resid.norm()
  if not ans: raise ArithmeticError(f'final {resid.c}')
  return S.norm(),ans
 rows = [one(*orientation) for orientation in permutations(xs)]
 assert len(rows) == 120
 results = [prod(row[j] for row in rows) % prime for j in range(2)]
 assert results == [1006,457]
 print("120 exact cubic-algebra gate norms 1006/457 mod 1021")


if __name__ == "__main__":
 gates(1021, (334,395,511,627,688))
