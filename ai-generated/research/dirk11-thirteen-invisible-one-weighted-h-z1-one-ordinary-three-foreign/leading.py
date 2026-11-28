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
 from functools import reduce
 for mode in ['pre','post']:
  for role in ['old','pivot','fourth','fifth','origin']:
   cast=B.c if mode=='pre' else Theta.c
   P,IP,I2P,H,Psi,Xip=make(cast)
   zz=cast(Z); aa,bb,ol,oroot,piv,end=map(cast,[a,b,old,other,1,1/Z])
   points={'old':ol,'other':oroot,'pivot':piv,'fourth':bb,'fifth':aa,'origin':end}
   paid=['old','other','pivot','fourth']
   t0=points[role]
   if mode=='pre':
    rho=cast(q0); g4=Xip(bb)*P(bb)/(bb-1-Psi(bb))
   else:
    rho=(th+cast(psi0))/(th-cast(psi1)); g4=th*(bb-1)*P(bb)/(1-th)
   gs={name:cast(0) for name in paid}; gs['fourth']=g4
   rows=[(points[name],IP(points[name])-gs[name]) for name in paid if name!=role]
   rhs0=[-U*j**3 for j,U in rows]+[-rho**3]
   if role in ('origin','fifth'):
    mat=[[U,U*j,U*j*j,-H(j),-H(j)*j] for j,U in rows]+[[cast(1),rho,rho*rho,cast(0),cast(0)]]
   else:
    mat=[[U,U*j,-H(j),-H(j)*j] for j,U in rows]+[[cast(1),rho,cast(0),cast(0)]]
   din=det(mat).inv()
   def solve(rhs):
    sol=[det([[rhs[j] if i==k else e for i,e in enumerate(M)] for j,M in enumerate(mat)])*din for k in range(len(mat))]
    assert all(sum(a*b for a,b in zip(M,sol))==v for M,v in zip(mat,rhs))
    return sol
   co=solve(rhs0); af=1-zz*aa; bf=1-zz*bb
   if role in ('origin','fifth'):
    f0,f1,f2,L0,L1=co
    c1=f2+rho; c0=f1+rho*c1
    assert -rho*c0==f0
    assert (rho**3+f2*rho*rho+f1*rho+f0)==0
    sm=2+zz*c1; pp=1+zz*c1+zz*zz*c0
    val=-3*af*af+5*af*sm-10*pp
    val.inv()
    print(p,mode,role,'pure fifth impossible with two nonzero other heads by anchored nodal test',flush=True)
    if mode=='pre' and role=='fifth':
     di=bf**5/5-(af+sm)*bf**4/4+(pp+af*sm)*bf**3/3-af*pp*bf*bf/2
     di.inv()
     print(p,mode,role,'even impure fifth impossible: pure fourth zero diagonal has only three donor numbers',flush=True)
    if mode=='post' and role=='fifth':
     rflat=1-zz*rho
     db=zz*th*(bb-1)
     headtap=bf**5/5-(af+sm)*bf**4/4+(pp+af*sm)*bf**3/3-af*pp*bf**2/2
     rowb=(headtap-db*bf*(bf-af)*(bf*bf-sm*bf+pp))/(rflat*(rflat-af)*(rflat*rflat-sm*rflat+pp))
     mp=reduce(lambda y,j:y*(bb-points[j]),[j for j in paid+['fifth','origin'] if j!='fourth'],cast(1))
     mr=reduce(lambda y,j:y*(rho-points[j]),paid+['fifth','origin'],cast(1))
     nr=-zz*(rho-1)*(1-th)*H(bb)*mp*(L0+L1*rho)/((bb-1)*P(bb)*mr*(rho*rho+c1*rho+c0))
     (rowb-nr).inv()
     print(p,mode,role,'impure fifth impossible: genuine pure fourth C5 tap to foreign leader disagrees with actual compensated reverse',flush=True)
    continue
   cl=solve([-U*j*j for j,U in rows]+[-rho*rho])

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
   f0,f1,l0,l1=[PV([x,y]) for x,y in zip(co,cl)]
   g1=v+rho; g0=f1+g1*rho
   assert f0==-g0*rho
   Qc=[-g0*t0,g0-g1*t0,g1-t0,PV.c(1)]
   phi=[]
   for j in range(4):
    qphi=PV.c(0)
    for i,yp in enumerate(Qc):
     if i>=j:
      qphi+=yp*((-zz)**3/zz**i*((-1)**j*comb(i,j)))
    phi.append(qphi)
   Mr=lambda x:reduce(lambda y,j:y*(x-points[j]),paid+['fifth','origin'],cast(1))
   Mpb=reduce(lambda y,j:y*(bb-points[j]),[j for j in paid+['fifth','origin'] if j!='fourth'],cast(1))
   if mode=='post':
    Kr=-zz*(rho-1)*(1-th)*H(bb)*Mpb/((bb-1)*P(bb))
    cstE=Kr/(rho-t0)
    zalpha=PV.c(Kr/Mr(rho))*(l0+l1*rho)
    Grho=PV.c(rho*rho)+g1*rho+g0
    db=zz*th*(bb-1)
   else:
    cstE=cast(0); zalpha=PV.c(0); Grho=PV.c(1); db=cast(0)
   rf=1-zz*rho
   def cf(sf,cx):
    Q=[cx(0)]*3; Q[-1]=cx(1)
    for j in range(2,0,-1):Q[j-1]=cx(phi[j])+sf*Q[j]
    assert cx(phi[0])+sf*Q[0]==0
    def integ(y):
     return sum(q*cx(y**(j+3)/(j+3)-af*y**(j+2)/(j+2)) for j,q in enumerate(Q))
    def val(y):
     return sum(q*cx(y**(j+1)*(y-af)) for j,q in enumerate(Q))
    return integ(af),cx(Grho)*(integ(bf)-cx(db)*val(bf))-cx(zalpha)*val(rf)
   Cat,Cbt=cf(PV.c(1-zz*t0),PV.c)
   for typ in ['weighted','unweighted']:
    tor=Ext(Qc[:-1] if typ=='weighted' else [g0,g1],PV.c)
    x=tor.gen(); cx=tor.c
    CCa,CCb=cf(1-x*cx(zz),cx)
    Oo=cx(1)
    for mark in paid:
     if mark!=role:Oo*=x-cx(points[mark])
    if typ=='weighted':
     lam=cx(l0)+cx(l1)*x-(cx(f0)+cx(f1)*x+cx(v)*x*x+x**3)*cx((IP(t0)-gs[role])/H(t0))
     C=CCa
    else:
     lam=(x-cx(t0))*(cx(l0)+cx(l1)*x)
     C=cx(Cbt)*CCa-cx(Cat)*CCb
    Rx=Oo*C
    n=len(Rx.v)
    M=list(zip(*[(lam*x**i).v for i in range(n)]))
    N=det(M)
    T=det([[Rx.v[i] if q==n-1 else e for q,e in enumerate(row)]for i,row in enumerate(M)])
    if typ=='unweighted':
     T-=Cat*N*(zz**4*cstE)
    print(p,mode,role,typ,'degree',T.deg(),N.deg(),flush=True)
    expect=3 if typ=='weighted' else (4 if mode=='pre' else 5)
    assert T.deg()==expect
    T.v[-1].inv()
    F0=lambda j:j**3+co[1]*j+co[0]
    F1=lambda j:j*j+cl[1]*j+cl[0]
    contact=[-F0(j)/F1(j) for j,_ in rows]
    if typ=='unweighted':
     contact+=[-F0(t0)/F1(t0)]
    def ev(Q,a):
     ans=cast(0)
     for v_ in reversed(Q.v):ans=ans*a+v_
     return ans
    for i,x1 in enumerate(contact):
     for x2 in contact[:i]:(x1-x2).inv()
     assert ev(T,x1)==ev(N,x1)==0
    if mode=='post' and typ=='unweighted':
     contact0=-Grho.v[0]/Grho.v[1]
     for x2 in contact:(contact0-x2).inv()
     ev(N,contact0).inv()
     h0=ev(g0,contact0); h1=ev(g1,contact0)
     (2*rho+h1).inv(); (t0*t0+t0*h1+h0).inv()
     assert ev(T,contact0)==0
    print(p,mode,role,typ,'exact contact closure',flush=True)

if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--prime',type=int,action='append')
 args=ap.parse_args()
 for prime in args.prime or [127]:
  run(prime,q['D'])
