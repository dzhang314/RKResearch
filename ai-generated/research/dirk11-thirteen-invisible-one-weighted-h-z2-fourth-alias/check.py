from pathlib import Path
from runpy import run_path
from flint import nmod_poly
from fractions import Fraction
import argparse
import sympy as S

# Audit the standard cardinal primitive independently of the modular tower.
T,D,E,F=S.symbols('T D E F')
I=T**5/5-(D+E+F)*T**4/4+(D*E+D*F+E*F)*T**3/3-D*E*F*T**2/2
assert S.expand(S.diff(I,T)-T*(T-D)*(T-E)*(T-F))==0 and I.subs(T,0)==0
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
 hh=[pe(H.nth(i))/pe(H.LC()) for i in range(5)]
 ca=hh[3]-r; cb=hh[2]-s-ca*r
 assert hh[1]==ca*s+cb*r and hh[0]==cb*s
 # All complement roots in one finite-free degree-two extension.
 Xb=Ext([cb,ca],E); b=Xb.gen(); a=-Xb.c(ca)-b
 P=lambda x:x*(x*x+x*r+s)
 IP=lambda x:x*x*(x*x/4+x*r/3+s/2)
 I2P=lambda x:x*x*x*(x*x/20+x*r/12+s/6)
 # Extend scalars explicitly when evaluating a polynomial over Xb.
 psi1=(4*r+3)/(5*(2*r+3)); psi0=-r/(5*(2*r+3)); xi=-r/(10*(2*r+3))
 (psi1+psi0).inv()
 def mnorm(u0,u1):
  return u0*u0-u0*u1*r+u1*u1*s
 mnorm(psi0+1,psi1-1).inv()
 pb=P(b); pa=P(a); pa.inv(); pb.inv()
 la=IP(a)/pa; ra=I2P(a)/pa
 t=b-1
 (t).inv(); (a-1).inv()
 (ra*(a-1+la)-(a-1)*la*la).inv()
 (b*psi1+psi0-(b-1)).inv()
 (psi0+1).inv()
 (psi1/Z+psi0-(1/Z-1)).inv()
 print(f"F{p}: clock gate Psi(q)-(q-1) is a unit for both old, pivot, both complementary and the two endpoint roles",flush=True)
 print(f"F{p}: pure diagonal primitive unit for either complementary weighted clock",flush=True)
 def H4(t):
  tz=t*Z
  return t*(42*tz**4-84*tz**3+56*tz*tz-14*tz+1)
 O=Ext([s,r],E); u=O.gen()
 L0,L1=(H4(u)/IP(u)).v
 L=lambda t: t*L1+L0
 C=(1+r+s)/(H4(E(1))/IP(E(1))-L(E(1)))
 f=lambda t:t*t+t*r+s+t*C*L1+C*L0
 Df=(H4(b)*C)/f(b)
 PsiB=b*psi1+psi0
 gg=IP(b)-Df; jj=I2P(b)-PsiB*Df
 (jj*(gg+(b-1)*P(b))-(b-1)*gg*gg).inv()
 (jj-(b-1)*gg).inv()
 print(f"F{p}: single foreign h-only, one ordinary alias outside the first four weights, both first-driver cases impossible.",flush=True)

 # If alias is fourth, ordinary shadow at the fifth may still apply
 # before a D-live intervening row. Keep both possible driver roots.
 Xig=-b*r*(b-1)/(10*(2*r+3))
 S2=Ext([-Xig/(b-1)**2,(Xig/(b-1)-PsiB)/(b-1)],Xb.c); yy=S2.gen()
 rawA=I2P(a)-(a*psi1+psi0)*(H4(a)*C)/f(a)
 rawB=IP(a)-(H4(a)*C)/f(a)
 (S2.c(rawA)-yy*S2.c((a-1)*rawB)).inv()
 print(f"F{p}: if ordinary alias is fourth, a subsequent literal fifth before any paid D-live ghost fails the compensated output.",flush=True)
 den=yy-S2.c(psi1); den.inv()
 gs=(yy+S2.c(psi0))/den
 # Forward pure C(5) and A h = 0 supply a new test for the
 # alias-fourth chart with a pre-ghost, using only the same f.
 q0=Xb.c((3*r+5)/(2*(r+2)))
 (q0*q0+q0*(r+C*L1)+(s+C*L0)).inv()
 Qf=Ext([Xb.c(s+C*L0),Xb.c(r+C*L1)],Xb.c); x=Qf.gen(); cc=Qf.c
 u=-cc(r+C*L1)-x
 star=lambda k:1-k*cc(Z)
 A,B,M,F=star(cc(a)),star(cc(b)),star(x),star(u)
 def nodint(y,nodes):
  c,d,e=nodes
  return y**5/5-(c+d+e)*y**4/4+(c*d+c*e+d*e)*y**3/3-c*d*e*y*y/2
 nodint(A,[M,F,A]).inv()
 nodint(A,[M,B,A]).inv()
 print(f"F{p}: if the alias is fourth with a prior ghost, forward first pure a requires all three earlier heads",flush=True)
 def lag(y,node,others):
  c,d,e=others
  return nodint(y,others)/(node*(node-c)*(node-d)*(node-e))
 hx=lambda X:(X-1/cc(Z))*(X-1)*(X*X+X*cc(r)+cc(s))*(X-cc(a))/(X-cc(q0))
 Am=lag(A,M,[A,F,B]); Af=lag(A,F,[A,M,B]); Ab=lag(A,B,[A,M,F])
 Bm=lag(B,M,[A,F,B]); Bf=lag(B,F,[A,M,B]); Bb=lag(B,B,[A,M,F])
 (hx(x)*(Am*Bb-Bm*Ab)+hx(u)*(Af*Bb-Bf*Ab)).inv()
 print(f"F{p}: two literal forward A h=0 reads eliminate alias-fourth with a prior D-live ghost",flush=True)

 # No prior ghost: earlier compensated gate forces dirty2 to
 # occur before a in reverse, at rho. In forward the same C5
 # donor set fixes aggregates at a,b, but b has live diagonal
 # and an exactly calculable extra physical dirty2 h tap.
 Rf=Ext([S2.c(s+C*L0),S2.c(r+C*L1)],S2.c); w=Rf.gen(); cc=Rf.c
 u=-cc(r+C*L1)-w
 star=lambda k:1-k*cc(Z)
 A,B,M,F=star(cc(a)),star(cc(b)),star(w),star(u)
 Aq,Aq2,At=lag(A,M,[A,F,B]),lag(A,F,[A,M,B]),lag(A,B,[A,M,F])
 Bq,Bq2,Bt=lag(B,M,[A,F,B]),lag(B,F,[A,M,B]),lag(B,B,[A,M,F])
 R=cc(gs); U=cc(yy); bb=cc(b); Pbb=cc(P(b)); delt=cc(Z)*U*(bb-1)
 ff=R*R+R*cc(r+C*L1)+cc(s+C*L0)
 Bprime=(bb-1/cc(Z))*(bb-1)*(bb*bb+bb*cc(r)+cc(s))*(bb-cc(a))
 dbh=-cc(H4(b)*Z*C)*Bprime*((R-1)*(1-U))/((R-bb)*ff*(bb-1)*Pbb)
 hx=lambda X:(X-1/cc(Z))*(X-1)*(X*X+X*cc(r)+cc(s))*(X-cc(a))/(X-R)
 readA=hx(w)*Aq+hx(u)*Aq2
 readB=hx(w)*Bq+hx(u)*Bq2+dbh
 (readA*(Bt-delt)-readB*At).inv()
 print(f"F{p}: two literal forward A h=0 reads also eliminate alias-fourth with the uniquely pinned post-driver dirty",flush=True)

if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--prime',type=int,action='append')
 a=p.parse_args()
 for prime in a.prime or [103, 113]:
   run(prime,q['D'])
