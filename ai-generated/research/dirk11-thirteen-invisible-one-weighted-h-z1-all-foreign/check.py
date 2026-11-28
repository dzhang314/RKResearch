from pathlib import Path
from runpy import run_path
from flint import nmod_poly
from fractions import Fraction
import argparse
import sympy as S
q=run_path(str(Path(__file__).with_name('projection.py')))
H=q['H']; z=q['z']
def run(p,ds):
 K=ds.monic()
 assert S.isprime(p) and p>11
 def rr(a):
  a=S.Rational(a)
  return int(a.p)*pow(int(a.q),-1,p)%p
 def nmp(a):
  if not isinstance(a,S.Poly):a=S.Poly(a,z,domain=S.QQ)
  return nmod_poly([rr(a.nth(i)) for i in range(a.degree()+1)] if not a.is_zero else [],p)

 assert rr(ds.LC())!=0
 modulus=nmp(K)
 assert modulus.degree()==ds.degree()
 class E:
  def __init__(self,a):
   if isinstance(a,E):self.q=a.q
   elif isinstance(a,nmod_poly):self.q=a%modulus
   else:
    a=Fraction(a); self.q=nmod_poly([a.numerator*pow(a.denominator,-1,p)%p],p)
  def __add__(self,b):return E(self.q+E(b).q)
  __radd__=__add__
  def __neg__(self):return E(-self.q)
  def __sub__(self,b):return self+-E(b)
  def __rsub__(self,b):return E(b)+-self
  def __mul__(self,b):return E(self.q*E(b).q)
  __rmul__=__mul__
  def inv(self):
   d,a,b=self.q.xgcd(modulus)
   assert d==1,"nonunit gcd degree %s"%d.degree()
   u=E(a)
   assert self*u==1
   return u
  def __truediv__(self,b):return self*E(b).inv()
  def __rtruediv__(self,b):return E(b)*self.inv()
  def __pow__(self,n):
   a=E(1); b=self
   while n:
    if n%2:a*=b
    b*=b;n//=2
   return a
  def __eq__(self,b):return self.q==E(b).q
 def pe(e):return E(nmp(e))
 def ev(c,y):
  a=E(0)
  for v in reversed(c):a=a*y+v
  return a
 def det(M):
  if len(M)==1:return M[0][0]
  return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
             for j,e in enumerate(M[0]))
 def norm(cols):
  return det(list(zip(*cols)))
 def Ext(conf,base):
  n=len(conf)
  class Cls:
   def __init__(self,v):self.v=v
   @staticmethod
   def c(t):return t if isinstance(t,Cls) else Cls([base(t)]+[base(0)]*(n-1))
   @staticmethod
   def gen():return Cls([base(0),base(1)]+[base(0)]*(n-2))
   def __add__(self,t):return Cls([a+b for a,b in zip(self.v,Cls.c(t).v)])
   __radd__=__add__
   def __neg__(self):return Cls([-a for a in self.v])
   def __sub__(self,t):return self+-Cls.c(t)
   def __rsub__(self,t):return Cls.c(t)+-self
   def __mul__(self,t):
    arr=[base(0)]*(2*n-1)
    for i,a in enumerate(self.v):
     for j,b in enumerate(Cls.c(t).v): arr[i+j]+=a*b
    for i in range(2*n-2,n-1,-1):
     for j in range(n):arr[i-n+j]-=arr[i]*conf[j]
    return Cls(arr[:n])
   __rmul__=__mul__
   def __pow__(self,k):
    ans=Cls.c(1);b=self
    while k:
     if k%2:ans*=b
     b*=b;k//=2
    return ans
   def __eq__(self,b):return self.v==Cls.c(b).v
   def inv(self):
    M=list(zip(*[(self*Cls.gen()**j).v for j in range(n)]))
    cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]]) for j in range(n)]
    d=sum(a*b for a,b in zip(cof,M[0])).inv()
    z=Cls([c*d for c in cof]);assert self*z==1
    return z
   def __truediv__(self,b):return self*Cls.c(b).inv()
   def __rtruediv__(self,b):return Cls.c(b)*self.inv()
  return Cls

 Z=E(nmod_poly([0,1],p))
 r=-pe(q['n0'])/pe(q['n1'])
 assert r!=0
 def eval2(F):
  f=S.Poly(F,q['r'],domain=S.QQ[z])
  return ev([pe(f.nth(i)) for i in range(f.degree()+1)],r)
 assert eval2(q['p0'])==eval2(q['p1'])==0
 s=r*r/(r+6); r.inv(); (2*r+3).inv();s.inv()
 hh=[pe(q['H'].nth(i))/pe(q['H'].LC()) for i in range(5)]
 ca=hh[3]-r; cb=hh[2]-s-ca*r
 assert hh[1]==ca*s+cb*r and hh[0]==cb*s
 # Ranges: monic old root chosen only in the old-alias chart;
 # in the pivot-alias chart this order-two extension just retains
 # both assignments of the unaliased ordinary pair.
 O=Ext([s,r],E); old=O.gen(); other=-old-r
 B=Ext([O.c(cb),O.c(ca)],O.c); b=B.gen(); a=-b-O.c(ca)
 psi1=(4*r+3)/(5*(2*r+3)); psi0=-r/(5*(2*r+3)); xi=-r/(10*(2*r+3))

 def make(kc):
  R,S_,Z_=map(kc,(r,s,Z))
  P=lambda x:x*(x*x+x*R+S_)
  IP=lambda x:x*x*(x*x/4+x*R/3+S_/2)
  I2P=lambda x:x*x*x*(x*x/20+x*R/12+S_/6)
  H=lambda x:x*(42*(Z_*x)**4-84*(Z_*x)**3+56*(Z_*x)**2-14*Z_*x+1)
  Psi=lambda x:x*kc(psi1)+kc(psi0)
  Xip=lambda x:x*(x-1)*kc(xi)
  return P,IP,I2P,H,Psi,Xip

 P,IP,I2P,H,Psi,Xip=make(B.c)
 T=b-1; q0=B.c((3*r+5)/(2*(r+2)))
 Theta=Ext([-Xip(b)/T**2,(Xip(b)/T-Psi(b))/T],B.c); th=Theta.gen()

 from math import comb
 for frame in ['pre-lead','post-lead','immediate']:
  cast=B.c if frame=='pre-lead' else Theta.c
  P,IP,I2P,H,Psi,Xip=make(cast)
  zz=cast(Z); AA,BB,j0,j1,piv=map(cast,[a,b,old,other,1])
  J4=H # no terminal head: the genuine Jacobi numerator includes X
  if frame=='pre-lead':
   rho=cast(q0); g4=Xip(BB)*P(BB)/(BB-1-Psi(BB))
  else:
   rho=(th+cast(psi0))/(th-cast(psi1))
   g4=th*(BB-1)*P(BB)/(1-th)
  inp=[(j,IP(j)) for j in [j0,j1,piv]]+[(BB,IP(BB)-g4)]
  if frame=='immediate':
   g5=Xip(AA)*P(AA)/(th*(AA-1)-Psi(AA))
   (g5-th*(AA-1)*P(AA)/(1-th)).inv()
   inp.append((AA,IP(AA)-g5))
  mat=[[U,U*x,-J4(x),-J4(x)*x,-J4(x)*x*x] for x,U in inp]
  rconst=[-U*x**4 for x,U in inp]; raff=[-U*x**3 for x,U in inp]
  if frame!='immediate':
   mat+=[[cast(1),rho,cast(0),cast(0),cast(0)]]
   rconst+=[-rho**4]; raff+=[-rho**3]
  detin=det(mat).inv()
  def solve(rhs):
   sol=[det([[rhs[j] if i==k else e for i,e in enumerate(M)] for j,M in enumerate(mat)])*detin for k in range(5)]
   assert all(sum(a*b for a,b in zip(M,sol))==v for M,v in zip(mat,rhs))
   return sol
  co=solve(rconst); cl=solve(raff)
  print(p,frame,'exact affine pencil',flush=True)

  # Polynomial algebra in the one free cubic coefficient.
  class PV:
   def __init__(self,x):
    self.v=list(x)
    while self.v and self.v[-1]==0:self.v.pop()
   @staticmethod
   def c(x):
    return x if isinstance(x,PV) else PV([cast(x)])
   def __add__(self,x):
    yy=PV.c(x).v
    return PV([(self.v[i] if i<len(self.v) else cast(0))+(yy[i] if i<len(yy) else cast(0))
               for i in range(max(len(self.v),len(yy)))])
   __radd__=__add__
   def __neg__(self):return PV([-x for x in self.v])
   def __sub__(self,x):return self+-PV.c(x)
   def __rsub__(self,x):return PV.c(x)+-self
   def __mul__(self,x):
    yy=PV.c(x).v
    arr=[cast(0)]*max(0,len(self.v)+len(yy)-1)
    for i,v in enumerate(self.v):
     for j,w in enumerate(yy):arr[i+j]+=v*w
    return PV(arr)
   __rmul__=__mul__
   def __truediv__(self,n):return self*cast(n).inv()
   def __pow__(self,n):
    r=PV.c(1); a=self
    while n:
     if n%2:r*=a
     a*=a;n//=2
    return r
   def __eq__(self,x):return self.v==PV.c(x).v
   def deg(self):return len(self.v)-1
  v=PV([cast(0),cast(1)])
  f0,f1,L0,L1,L2=[PV([cc,ll]) for cc,ll in zip(co,cl)]
  if frame=='immediate':
   qs=[f0,f1,PV.c(0),v]
  else:
   g2=v+rho; g1=g2*rho; g0=f1+g1*rho
   assert f0==-g0*rho
   qs=[g0,g1,g2]
  d=len(qs); X=Ext(qs,PV.c); x=X.gen(); cv=X.c; ZP=PV.c(zz)
  phi=[]
  for j in range(d+1):
   qphi=PV.c(0)
   for i,y in enumerate(qs+[PV.c(1)]):
    if i>=j:
     qphi+=y*((-zz)**d/zz**i*((-1)**j*comb(i,j)))
   phi.append(qphi)
  sf=1-x*cv(zz); qp=[cv(0)]*d; qp[-1]=cv(1)
  for j in range(d-1,0,-1):qp[j-1]=cv(phi[j])+sf*qp[j]
  assert cv(phi[0])+sf*qp[0]==0
  Af=1-zz*AA
  if frame=='immediate':
   R0=sum(q*cv(Af**(k+2)/(k+2)) for k,q in enumerate(qp))
  else:
   R0=sum(q*cv(Af**(k+3)/(k+3)-Af**(k+3)/(k+2)) for k,q in enumerate(qp))
  R=R0*(x-1)*(x*x+x*cv(r)+cv(s))*(x-cv(BB))
  if frame=='immediate':R*=x-cv(AA)
  L=cv(L0)+cv(L1)*x+cv(L2)*x*x
  M=list(zip(*[(L*x**i).v for i in range(d)]))
  norm=det(M)
  T=det([[R.v[j] if k==d-1 else e for k,e in enumerate(row)] for j,row in enumerate(M)])
  print(p,frame,'degrees',T.deg(),norm.deg(),flush=True)
  assert T.deg()==len(inp)
  T.v[-1].inv()
  ff0=lambda z:z**4+co[1]*z+co[0]
  ff1=lambda z:z**3+cl[1]*z+cl[0]
  pars=[-ff0(j)/ff1(j) for j,U in inp]
  def ev(F,a):
   y=cast(0)
   for c in reversed(F.v):y=y*a+c
   return y
  for i,c in enumerate(pars):
   for oldpar in pars[:i]:(c-oldpar).inv()
   assert ev(T,c)==ev(norm,c)==0
  print(p,frame,'nonzero leading and exactly ordinary forbidden contacts',flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [127]:
   run(prime,q['D'])
