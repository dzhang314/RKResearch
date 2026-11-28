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

 # Leading true foreign ghost, either before b or before compensated a.
 for frame in ['pre','post']:
  base=B.c if frame=='pre' else Theta.c
  P,IP,I2P,H,Psi,Xip=make(base)
  j0,j1,z1,br,ar,end=map(base,[old,other,1,b,a,1/Z]); zz=base(Z)
  roles={'old':j0,'other':j1,'pivot':z1,'fourth':br,'fifth':ar,'origin':end}
  paid=['old','other','pivot','fourth']
  T=br-1
  if frame=='pre':
   rho=base(q0); g4=Xip(br)*P(br)/(T-Psi(br))
  else:
   rho=(th+base(psi0))/(th-base(psi1)); g4=th*T*P(br)/(1-th)
  data={r:IP(roles[r])-(g4 if r=='fourth' else base(0)) for r in paid}
  for tag in [('old','other'),('old','pivot'),('old','fourth'),('old','fifth'),('old','origin'),
              ('pivot','fourth'),('pivot','fifth'),('pivot','origin')]:
   nodes=[(roles[r],data[r]) for r in paid if r not in tag]
   assert len(nodes) in (2,3)
   if len(nodes)==3:
    mat=[[U,U*j,-H(j)] for j,U in nodes]; vals=[-U*j*j for j,U in nodes]
    inv=det(mat).inv()
    F0,F1,Cc=[det([[vals[j] if i==k else e for i,e in enumerate(row)] for j,row in enumerate(mat)])*inv for k in range(3)]
    (rho*rho+F1*rho+F0).inv()
    print(p,frame,tag,'both unaliased early and unaliased fourth forbid foreign leader',flush=True)
    continue
   # Quadratic F=(X-rho)(X-w), solve for the other pole and C
   j,U=nodes[0]; k,V=nodes[1]
   z1,z2=U*(j-rho),V*(k-rho)
   H1,H2=H(j),H(k)
   dd=z1*H2-z2*H1
   w=(z1*j*H2-z2*k*H1)/dd
   Cc=z1*z2*(k-j)/dd
   assert z1*(j-w)==Cc*H1 and z2*(k-w)==Cc*H2
   F=lambda x:(x-rho)*(x-w)
   ua=1-zz*ar
   rest=[1-zz*x for x in [w,roles[tag[0]],roles[tag[1]]]]
   for i,p0 in enumerate(rest):
    for q1 in rest[i+1:]:
     (-3*ua*ua+5*ua*(p0+q1)-10*p0*q1).inv()
   p0,q1,t1=rest; ss=p0+q1+t1; bb=p0*q1+p0*t1+q1*t1
   dao=(ua**5/5-ss*ua**4/4+bb*ua**3/3-p0*q1*t1*ua*ua/2)/(zz*ua*(ua-p0)*(ua-q1)*(ua-t1))
   gx=IP(ar)-Cc*H(ar)/F(ar)
   jx=I2P(ar)-Psi(ar)*Cc*H(ar)/F(ar)
   if frame=='pre':
    h=(ar-1)*gx-jx
    (dao*h-(ar-br)*(h-dao*(ar-1)*P(ar))).inv()
   else:
    en=gx-th*(ar-1)*P(ar)/(1-th)
    e1=(jx-th*(ar-1)*gx)/(1-th)
    (dao*e1-(ar-rho)*(e1-dao*en)).inv()
   print(p,frame,tag,'all three remaining heads before a and true fifth diagonal debit fails',flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [103,127]:
   run(prime,q['D'])
