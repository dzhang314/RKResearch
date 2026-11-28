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

 # No-preghost immediate fifth, with at least one early mark.
 cast=Theta.c
 P,IP,I2P,H,Psi,Xip=make(cast)
 j0,j1,z1,br,ar,end=map(cast,[old,other,1,b,a,1/Z])
 roles={'old':j0,'other':j1,'pivot':z1,'fourth':br,'fifth':ar,'origin':end}
 sampled=['old','other','pivot','fourth','fifth']
 T=br-1
 g4=th*T*P(br)/(1-th)
 g5=Xip(ar)*P(ar)/(th*(ar-1)-Psi(ar))
 (g5-th*(ar-1)*P(ar)/(1-th)).inv()
 gs=[cast(0),cast(0),cast(0),g4,g5]
 data={role:IP(roles[role])-g for role,g in zip(sampled,gs)}
 gout={r:g for r,g in zip(sampled,gs)}
 ZZ=cast(Z)
 J4=lambda x:42*(x*ZZ)**4-84*(x*ZZ)**3+56*(x*ZZ)**2-14*(x*ZZ)+1
 for tag in ['old','pivot','fourth','fifth','origin']:
  nodes=[(roles[r],data[r]) for r in sampled if r!=tag]
  mat=[[U,U*j,-J4(j),-j*J4(j)] for j,U in nodes[:4]]; vals=[-U*j*j for j,U in nodes[:4]]
  inv=det(mat).inv()
  f0,f1,L0,L1=[det([[vals[j] if i==k else e for i,e in enumerate(row)] for j,row in enumerate(mat)])*inv for k in range(4)]
  F=lambda x:x*x+x*f1+f0
  Lam=lambda x:L0+L1*x
  print(p,tag,'reconstructed affine shadow',flush=True)
  if len(nodes)>4:
   j,U=nodes[4]
   (U*F(j)-Lam(j)*J4(j)).inv()
   print(p,tag,'extra unaliased read impossible',flush=True)
   continue
  Eq=Ext([f0,f1],cast); k=Eq.c; u=Eq.gen(); v=-u-k(f1)
  t0=k(roles[tag]); bn,an,zc,wt=map(k,[br,ar,Z,th])
  head=[u,v,k(0),t0]; sf=[1-zc*x for x in head]
  af=1-zc*an
  normroots=[k(roles[j]) for j in sampled+['origin']]
  def prod(L):
   n=k(1)
   for x in L:n*=x
   return n
  M=lambda x:prod(x-j for j in normroots)
  J4f=lambda x:42*(zc*x)**4-84*(zc*x)**3+56*(zc*x)**2-14*(zc*x)+1
  IPf=lambda x:x*x*(x*x/4+x*k(r)/3+k(s)/2)
  FF=lambda x:x*x+x*k(f1)+k(f0)
  LL=lambda x:k(L0)+k(L1)*x
  h=lambda x:M(x)/((x-t0)*LL(x))
  hu,hv,hz=[h(j) for j in head[:3]]
  def tap(q,n,other):
   c,d,e=other
   den=n*(n-c)*(n-d)*(n-e)
   return (q**5/5-(c+d+e)*q**4/4+(c*d+c*e+d*e)*q**3/3-c*d*e*q*q/2)/den
  aa=[tap(af,x,[sf[j] for j in range(4) if i!=j]) for i,x in enumerate(sf)]
  fbare=-(hu*aa[0]+hv*aa[1]+hz*aa[2])/aa[3]
  G=IPf(t0)-J4f(t0)*LL(t0)/FF(t0)
  mt=prod(t0-k(roles[j]) for j in sampled+['origin'] if j!=tag)
  weighted=-J4f(t0)*mt/(FF(t0)*(G-k(gout[tag])))
  for shape,Ht in [('foreign',fbare),('ordinary',weighted)]:
   hh=[hu,hv,hz,Ht]
   for j in range(4):
    for n in range(j+1,4):
     p0,q0_=sf[j],sf[n]
     (hh[n]*p0**3*(2*q0_-p0)-hh[j]*q0_**3*(2*p0-q0_)).inv()
   print(p,tag,shape,'all first-two orders impossible',flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [127]:
   run(prime,q['D'])
