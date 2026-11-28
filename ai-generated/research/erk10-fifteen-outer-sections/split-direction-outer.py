#!/usr/bin/env python3
import sys,json
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import QQ,Poly,symbols,factor
from sympy.polys.fields import field
from fractions import Fraction as F
from math import comb
class Curve:
 def __init__(self,coeff):
  self.a,self.b,self.c=coeff
 def y2(self,x):return x**3+self.a*x*x+self.b*x+self.c
 def add(self,P,Q):
  if P is None:return Q
  if Q is None:return P
  x,y=P;X,Y=Q
  if x==X:
   if y==-Y:return None
   assert y==Y
   m=(3*x*x+2*self.a*x+self.b)/(2*y)
  else:m=(Y-y)/(X-x)
  Xnew=m*m-self.a-x-X
  Ynew=m*(x-Xnew)-y
  assert Ynew**2==self.y2(Xnew)
  return Xnew,Ynew
class Quartic:
 def __init__(self,poly,R0,Q):
  self.R0,self.Q=R0,Q
  self.poly=poly
  def coeff(k):
   return sum(poly[i]*comb(i,k)*R0**(i-k)for i in range(k,5))
  a0,a1,a2,a3,a4=self.a=[coeff(k)for k in range(5)]
  assert Q*Q==a0 and Q
  self.l=L=a1/(2*Q)
  self.sc=b=8*Q
  self.E=Curve([4*a2,b*(4*L*a3-8*Q*a4),b*b*(a3*a3+4*a4*(L*L-a2))])
 def to_E(self,P):
  R,y=P;z=R-self.R0
  a0,a1,a2,a3,a4=self.a
  if not z:
   if y==self.Q:return None
   assert y==-self.Q
   u=(self.l**2-a2)/(2*self.Q)
  else:u=(y+self.Q+self.l*z)/(z*z)
  v=2*(u*u-a4)*z-(2*u*self.l+a3)
  x,y=u*self.sc,v*self.sc
  assert y*y==self.E.y2(x)
  return x,y
 def from_E(self,P):
  if P is None:return self.R0,self.Q
  a0,a1,a2,a3,a4=self.a
  x,y=P
  u,v=x/self.sc,y/self.sc
  B=2*u*self.l+a3;D=2*(u*u-a4)
  if D:z=(v+B)/D
  elif v==-B and B:z=(self.l*self.l-2*u*self.Q-a2)/B
  else:return None
  V=u*z*z-self.Q-self.l*z
  return self.R0+z,V

def conj_root(W,z):
 assert W[2] and not val(W,z)
 return -W[1]/W[2]-z
def synthetic(U,W,r):
 u2,u1=U[2],U[1];w2,w1=W[2],W[1]
 # Evaluate functions of R as coefficients ordered by degree, avoiding cancellation.
 F1=add(add(scale(W,u2),scale(U,-w2)),[0]+W)
 F0=add(add(scale(W,u1),scale(U,-w1)),[0]+F1)
 assert not any(F1[3:]) and not any(F0[3:])
 D=add(mul(F1[:3],F1[:3]),scale(mul(W,F0[:3]),-4))
 return F1[:3],F0[:3],D
def phi(c,z):
 U,W=outer_pencil(c,z*0)
 _,W1=outer_pencil(c,z*0+1)
 vf=val(W,z);vf1=val(W1,z);f=vf/(vf-vf1)
 U,W=outer_pencil(c,f)
 assert val(W,z)==0
 j=conj_root(W,z)
 G,H,T=synthetic(U,W,z)
 D=T[::-1]
 q0=2*W[2]*z+W[1]
 assert q0*q0==D[0] and q0
 q1=D[1]/(2*q0);q2=(D[2]-q1*q1)/(2*q0)
 rr=-(D[4]-q2*q2)/(D[3]-2*q1*q2)
 yy=val([q0,q1,q2],1/rr)*rr*rr
 assert yy*yy==val(T,rr)
 s,p=val(G,rr)/val(W,rr),val(H,rr)/val(W,rr)
 q=yy/val(W,rr)
 g,h=(-s+q)/2,(-s-q)/2
 U1=add(U,scale(W,-val(U,rr)/val(W,rr)))
 assert all(val(U1,x)==0 for x in [g,h,rr])
 return f,j,rr,g,h,U,W

def inline(c,z):
 K,f0=field("f",QQ)
 f,j,r,g,h,U,W=phi(K(c),K(z))
 rational=lambda q:F(q.as_expr()) if hasattr(q,"as_expr") else F(q)
 return rational(f),rational(j),[rational(v)for v in U],[rational(v)for v in W]
def orbit():
 from unified import tail
 c,z=F(1,2),F(11,34)
 f,j,U,W=inline(c,z)
 assert (f,j)==(F(233,414),F(29,35))
 F1,F0,D=synthetic(U,W,z)
 q=2*W[2]*z+W[1]
 Q=Quartic(D[::-1],F(0),q)
 P=Q.to_E((F(0),-q))
 W0=None
 for _ in range(7):W0=Q.E.add(W0,P)
 x,y=Q.from_E(W0);R=1/x
 u=val(W,R)
 T1,T0=val(F1,R)/u,val(F0,R)/u
 q0=y/x**2/u
 assert q0*q0==T1*T1-4*T0 and q0
 g,h=(-T1+q0)/2,(-T1-q0)/2
 for gg,hh in [(g,h),(h,g)]:
  D=tail(c,gg,R)
  assert (D["f"],D["h"],D["origin"])==(f,hh,False)
 assert all(0<v<1 for v in [f,g,h,R,c]) and distinct([0,1,c,g,h,R,f])
 assert F(46,1000)<R<F(47,1000) and F(864,1000)<g<F(865,1000) and F(428,1000)<h<F(429,1000)
 K,t=field('tau',QQ);cc=K(c)
 C,*_=linear_head(cc,[t,-cc+(delta(cc)-1)*t/cc,1],K(f),K(R))
 P=Poly(C.numer.as_expr(),symbols('tau')).primitive()[1]
 assert [int(P.nth(i))%13 for i in range(4)]==[12,9,11,10]
 assert all(P.eval(j0)%13 for j0 in range(13)) and P.degree()==3
 print(json.dumps(dict(c=c,f=f,R=R,g=g,h=h,direction_roots=[z,j],orbit_multiple=7,
    fully_rational_outer=True,rational_inner_product_excluded_mod13=True,full_order_certificate=False),default=str,separators=(',',':')))
def verify():
 from unified import tail
 K,t=field("tau",QQ)
 c,z=F(1,2),F(0)
 f,j,r,g,h,*_=phi(K(c),K(z))
 assert [F(v.as_expr())for v in (f,r,g,h)]==list(map(F,['4/3','3056/7425','165/1748','1311/1528']))
 C,*_=linear_head(K(c),[t,-c+(delta(c)-1)*t/c,1],f,r)
 p=Poly(C.numer.as_expr(),symbols("tau")).primitive()[1]
 assert list(reversed([int(x)%17 for x in p.all_coeffs()]))==[13,1,5,4]
 assert all(p.eval(u)%17 for u in range(17))
 print("first osculation z=0 paid outer, irreducible cubic retaining degree 3 mod17 with residues [13,1,5,4]")
if __name__=="__main__":
 if sys.argv[3:]==["--fixture"]:orbit()
 else:verify()
