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

 # The scalar one-pole form has two ordinary holes, not one.
 # Retain old-root and complementary assignments throughout.
 for name,j,k in [('both-old',B.c(old),B.c(other)),('old-and-pivot',B.c(old),B.c(1))]:
  j4=lambda x:42*(x*B.c(Z))**4-84*(x*B.c(Z))**3+56*(x*B.c(Z))**2-14*(x*B.c(Z))+1
  cj,ck=IP(j)/j4(j),IP(k)/j4(k)
  pole=(j*cj-k*ck)/(cj-ck); Cc=(j-pole)*cj
  (pole-q0).inv()
  # Any pure fourth conflicts with two unaliased early reads.
  gb=IP(b)-Cc*j4(b)/(b-pole); jb=I2P(b)-Psi(b)*Cc*j4(b)/(b-pole)
  (jb-(b-1)*gb).inv()
  (jb*(gb+(b-1)*P(b))-(b-1)*gb*gb).inv()
  if name=='both-old':
   (IP(B.c(1))*(1-pole)-Cc*j4(B.c(1))).inv()
  # When b itself is a hole, a is pure. No diagonal information
  # at the hole beyond the actual fourth compensation is assumed.
  rr=(th+Theta.c(psi0))/(th-Theta.c(psi1))
  (Theta.c(pole)-rr).inv()
  ga=IP(a)-Cc*j4(a)/(a-pole); ja=I2P(a)-Psi(a)*Cc*j4(a)/(a-pole)
  (Theta.c(ja)-th*Theta.c((a-1)*ga)).inv()
  print(f"F{p}: {name} two early unaliased reads exclude pure or aliased fourth in every driver branch",flush=True)

 for tag,k in [('old',B.c(old)),('pivot',B.c(1))]:
  for frame in ['pre','post']:
   base=B.c if frame=='pre' else Theta.c
   k1=base(k); aa=base(a); bb=base(b)
   P,IP,I2P,H,Psi,Xip=make(base)
   zz=base(Z)
   J4=lambda x:42*(x*zz)**4-84*(x*zz)**3+56*(x*zz)**2-14*(x*zz)+1
   ck=IP(k1)/J4(k1)
   if frame=='pre':
    buf=Xip(bb)*P(bb)/(bb-1-Psi(bb))
    w=base(q0)
   else:
    buf=th*(bb-1)*P(bb)/(1-th)
    w=(th+base(psi0))/(th-base(psi1))
   Ub=IP(bb)-buf
   (Ub*(bb-w)-J4(bb)*ck*(k1-w)).inv()
   print(f"F{p}: {tag} single unaliased prefix makes {frame} genuine foreign leader impossible",flush=True)
   if frame=='post':
    af=Xip(aa)*P(aa)/(th*(aa-1)-Psi(aa))
    Ua=IP(aa)-af
    d1=Ub-J4(bb)*ck; r1=Ub*bb-J4(bb)*ck*k1
    d2=Ua-J4(aa)*ck; r2=Ua*aa-J4(aa)*ck*k1
    (d1*r2-d2*r1).inv()
    print(f"F{p}: {tag} single unaliased prefix excludes immediate fifth by inconsistent two linear pole rows",flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [103,127]:
   run(prime,q['D'])
