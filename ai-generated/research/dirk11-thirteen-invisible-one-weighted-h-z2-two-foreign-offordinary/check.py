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

 for frame in ['pre','post']:
  cast=B.c if frame=='pre' else Theta.c
  P,IP,I2P,H,Psi,Xip=make(cast)
  ZZ=cast(Z)
  A,Bb,Tb,j0,j1,piv=map(cast,[a,b,b-1,old,other,1])
  if frame=='pre':
   rho=cast(q0); d_b=cast(0)
   g_b=Xip(Bb)*P(Bb)/(Tb-Psi(Bb))
  else:
   rho=(th+cast(psi0))/(th-cast(psi1)); d_b=th*Tb
   g_b=th*Tb*P(Bb)/(1-th)

  inp=[(x,IP(x)) for x in [j0,j1,piv]]+[(Bb,IP(Bb)-g_b)]
  mat=[[U,U*x,-H(x),-H(x)*x] for x,U in inp]
  detin=det(mat).inv()
  def solve(vals):
   sol=[det([[vals[j] if i==k else e for i,e in enumerate(M)] for j,M in enumerate(mat)])*detin for k in range(4)]
   assert all(sum(a*b for a,b in zip(M,sol))==v for M,v in zip(mat,vals))
   return sol
  k0,k1,l0,l1=solve([-U*x**3 for x,U in inp])
  q0_,q1_,r0_,r1_=solve([-U*x**2 for x,U in inp])
  F0eval=lambda x:x**3+k1*x+k0
  F1eval=lambda x:x*x+q1_*x+q0_
  if p==103:
   for node in [cast(0),cast(1)/ZZ,j0,j1,piv,A,Bb]:
    (rho-node).inv()
  alpha=-F0eval(rho)/F1eval(rho)
  f1=k1+alpha*q1_; f0=k0+alpha*q0_
  assert rho**3+alpha*rho*rho+f1*rho+f0==0
  ct=alpha+rho; bt=f1+rho*ct
  assert f0==-rho*bt
  uf=1-ZZ*A
  ps=2+ZZ*ct; pp=1+ZZ*ct+ZZ*ZZ*bt
  (-3*uf*uf+5*uf*ps-10*pp).inv()
  print(f"F{p}: {frame} leading foreign head impossible by missing-donor ordinary C5",flush=True)
  # Polynomial algebra in f2 over the entire unsplit clock tower.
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
  w=PV([cast(0),cast(1)])
  F0,F1,F2=PV([k0,q0_]),PV([k1,q1_]),w
  L0,L1=PV([l0,r0_]),PV([l1,r1_])
  Xtor=Ext([F0,F1,F2],PV.c); x=Xtor.gen(); kv=Xtor.c
  ZP=PV.c(ZZ)
  phi2=-(3+ZP*w); phi1=3+2*ZP*w+ZP*ZP*F1
  sf=1-x*kv(ZZ); af=1-ZZ*A
  Q1=sf+kv(phi2); Q0=sf*sf+sf*kv(phi2)+kv(phi1)
  ox=(x-1)*(x*x+x*kv(r)+kv(s))*(x-kv(Bb))
  ar=x*x+x*kv(w+rho)+kv(F1+w*rho+PV.c(rho*rho))
  al=x*x*kv(L1*L1)+x*kv(w*L1*L1-L0*L1)+kv(L0*L0-w*L0*L1+F1*L1*L1)
  NL=L0**3-w*L0**2*L1+F1*L0*L1**2-F0*L1**3
  FR=PV.c(rho**3)+w*(rho*rho)+F1*rho+F0
  assert (ar*(x-kv(rho))) == -kv(FR)
  assert (al*(kv(L0)+x*kv(L1)))==kv(NL)
  def num(y):
   y=kv(y)
   Q=(y**5)*kv(cast(1)/5)+(Q1-kv(af))*y**4*kv(cast(1)/4)+(Q0-kv(af)*Q1)*y**3*kv(cast(1)/3)-kv(af)*Q0*y*y*kv(cast(1)/2)
   return -(ox*ar*al*Q).v[2]
  T_a=num(af)
  assert T_a.deg()==4 and NL.deg()==4
  T_a.v[-1].inv(); NL.v[-1].inv()
  pars=[-F0eval(j)/F1eval(j) for j,_ in inp]
  for v,i in enumerate(pars):
   for j in pars[:v]:
    (i-j).inv()
   def at(F):
    ans=cast(0)
    for c in reversed(F.v):ans=ans*i+c
    return ans
   assert at(T_a)==at(NL)==0
  assert T_a*NL.v[-1]==NL*T_a.v[-1]
  print(f"F{p} {frame}: four distinct listed contacts, degree four and live leading coefficient of pure Ah determinant; all roots are forbidden pole contacts",flush=True)

  if frame=='post':
   ga=Xip(A)*P(A)/(th*(A-1)-Psi(A))
   U=IP(A)-ga
   dv=U*F1eval(A)-H(A)*(r0_+A*r1_)
   dg=U*F0eval(A)-H(A)*(l0+A*l1)
   v5=-dg/dv
   EA=ga-th*(A-1)*P(A)/(1-th)
   EA.inv()
   f5_2=v5; f5_1=k1+v5*q1_; f5_0=k0+v5*q0_
   af0=1-ZZ*A
   c2=-(3+ZZ*f5_2)
   c1=3+2*ZZ*f5_2+ZZ*ZZ*f5_1
   c0=-(1+ZZ*f5_2+ZZ*ZZ*f5_1+ZZ**3*f5_0)
   (af0**5/5+c2*af0**4/4+c1*af0**3/3+c0*af0**2/2).inv()
   print(f"F{p}: {frame} immediate fifth impossible; its compensated zero diagonal cannot pay its actual forward C5 nodal primitive",flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [103, 127]:
   run(prime,q['D'])
