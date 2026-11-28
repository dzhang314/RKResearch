from pathlib import Path
from runpy import run_path
from flint import nmod_poly
from fractions import Fraction
import argparse
import sympy as S

# Audit the cardinal primitive independently of the finite-free checks.
y,j,k,l=S.symbols('y j k l')
ii=y**5/5-(j+k+l)*y**4/4+(j*k+j*l+k*l)*y**3/3-j*k*l*y**2/2
assert S.expand(S.diff(ii,y)-y*(y-j)*(y-k)*(y-l))==0
assert ii.subs(y,0)==0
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
  P,IP,I2P,HPsi,Psi,Xip=make(cast)
  ZZ=cast(Z)
  J4=lambda x:42*(ZZ*x)**4-84*(ZZ*x)**3+56*(ZZ*x)**2-14*ZZ*x+1
  A,Bb,Tb,j0,j1,piv=map(cast,[a,b,b-1,old,other,1])
  if frame=='pre':
   rho=cast(q0); d_b=cast(0)
   g_b=Xip(Bb)*P(Bb)/(Tb-Psi(Bb))
  else:
   rho=(th+cast(psi0))/(th-cast(psi1)); d_b=th*Tb
   g_b=th*Tb*P(Bb)/(1-th)

  def mkrow(x, U):
   J=J4(x)
   return [U,U*x,-J,-J*x],-U*x*x
  aug=[mkrow(x,IP(x)) for x in [j0,j1,piv]]+[mkrow(Bb,IP(Bb)-g_b)]
  mat=[M for M,_ in aug]; vals=[v for _,v in aug]
  adj=det(mat).inv()
  sol=[det([[vals[j] if i==k else e for i,e in enumerate(M)] for j,M in enumerate(mat)])*adj for k in range(4)]
  assert all(sum(a*b for a,b in zip(M,sol))==v for M,v in aug)
  f0,f1,l0,l1=sol
  f=lambda j:j*j+f1*j+f0
  l=lambda j:l0+j*l1
  f(A).inv(); f(Bb).inv()
  print(p,frame,'shadow reconstructed',flush=True)
  if frame=='post':
   ga=IP(A)-J4(A)*l(A)/f(A); ja=I2P(A)-Psi(A)*J4(A)*l(A)/f(A)
   (ja-th*(A-1)*ga).inv()
   print(p,frame,'no direct fifth',flush=True)
  f(rho).inv()
  if p==103:
   for j in [cast(0),cast(1)/ZZ,j0,j1,piv,A,Bb]:
    (rho-j).inv()
  print(p,frame,'lead ghost necessarily dirty by ordinary and foreign guards',flush=True)
  F=Ext([f0,f1],cast); x=F.gen(); k=F.c; u=-x-k(f1)
  af,bf,xf,uf=map(lambda j:1-j*k(Z),[k(A),k(Bb),x,u]); tf=k(1)
  def nod(y,j,l,m):
   return y**5/5-(j+l+m)*y**4/4+(j*l+j*m+l*m)*y**3/3-j*l*m*y*y/2
  nod(af,xf,uf,af).inv(); nod(af,xf,tf,af).inv()
  print(p,frame,'all three heads before a',flush=True)
  def lag(y,n,opts):
   j,l,m=opts
   return nod(y,j,l,m)/(n*(n-j)*(n-l)*(n-m))
  wa_x=lag(af,xf,[af,uf,tf]); wa_u=lag(af,uf,[af,xf,tf])
  wa_t=lag(af,tf,[af,xf,uf])
  rn=k(rho); an=k(A); bn=k(Bb); sn=k(s); rr=k(r); end=1/k(Z)
  h=lambda j:(j-end)*(j-1)*(j*j+j*rr+sn)*(j-an)*(j-bn)/((j-rn)*(k(l0)+j*k(l1)))
  (h(x)*wa_x+h(u)*wa_u+h(k(0))*wa_t).inv()
  print(p,frame,'full forward A h contradiction',flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [103, 127]:
   run(prime,q['D'])
