#!/usr/bin/env python3
# Fixed-pole census for the genuinely coupled zero marker.
from sympy import symbols, Rational, expand, factor
X,Y,k,S,e,j=symbols('X Y k S e j')
def Vh(X):return X**2*(2-X)
def Wh(X):return X**2*(X-1)*(3*X-7)/3
def paid_quintic(X,V):return (X**5+V*(X**2+X-3))/5
tap53=(4-2*k)/3;tap54=(k+4)/12;taps6=S**2*(S-1)
W5=-4*tap54
assert expand(tap53+16*tap54+W5/5-paid_quintic(2,k))==0
assert expand(5*taps6/3+Wh(S)/5-paid_quintic(S,Vh(S)))==0
assert expand(k*k+4*k+3*k*W5)==0
def U(X):return 2*X**2+(2-3*e)*X+3*j
def V(X):return X*(X-2)
assert factor(U(X)*V(Y)-U(Y)*V(X))==factor((Y-X)*((6-3*e)*X*Y+3*j*(X+Y-2)))
print('Actual fifth/sixth quintic inputs and the secant involution: exact.',flush=True)
from itertools import permutations
from math import lcm
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
prime=1609; C=fmpz_mod_poly_ctx(prime); D5=C([-1,20,-120,300,-330,132]); T=C.gen()
rr=sorted(D5.roots(),key=lambda q:int(q[0])); assert [int(z) for z,m in rr]==[256,464,805,1146,1354] and all(m==1 for _,m in rr) and 132%prime!=0
def lift(F,Z,g):return Z([F(int(a))for a in g.coeffs()])
def check(S,R,F,Z,N,DD,harm):
 X=Z.gen(); z=Z(0)
 f=lambda x:x*x*(2-x)
 wh=lambda x:x*x*(x-1)*(3*x-7)/3
 w0=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)/12
 nodes=[F(1),F(2),S,R]
 def lag(Y):
  tot=z
  for a,b in zip(nodes,Y):
   q=Z(b)
   for u in nodes:
    if u!=a:q=q*(X-u)/(a-u)
   tot=tot+q
  return tot
 assert all(a!=0 for a in nodes) and all(a!=b for a,b in permutations(nodes,2)) and f(S)!=0 and f(R)!=0
 Q=(X-S)*(X-R);q2=Q(2)
 U0=f(X)-4*(X-1)*Q/q2
 UK=lag([F(0),F(0),F(3)*S*wh(S)/(2*f(S)),F(3)*R*wh(R)/(2*f(R))])
 assert UK(0)!=0
 k=-U0(0)/UK(0)
 assert k!=0 and k!=-4
 R3=U0+k*UK
 assert R3(0)==0 and R3(1)==1 and R3(2)==-4
 Q1=-3*k*X/2
 W=DD*w0(X,Z(0))+(w0(X,Z(1))-w0(X,Z(0)))*N
 E8=N*N-N*DD*R3-Q1*DD*W
 old=X**2*(X-1)*Q
 H,e=divmod(E8,old);assert e==0
 assert H.degree()==5
 assert H.gcd(X*(X-1)*(X-2)*Q*DD).degree()==0
 assert H.gcd(harm).degree()==0
 # D0/D+ is (2X^2+(2-3(S+R))X+3SR)/(2X(X-2)).
 # At X=y and X=z the cross-product divided by z-y is
 # (3(S+R)-6)yz-3SR(y+z)+6SR.
 E=S+R; J=S*R
 lead=(3*E-6)*X-3*J; core=3*J*(X-2)
 P=sum((H[i]*core**i*lead**(H.degree()-i)for i in range(H.degree()+1)),z)
 ok=H.gcd(P)
 assert ok.degree()==0
for power in (0,1,2):
 count=0
 for a,m in rr:
  t=a/2; Na=(T*D5)//(T-a); assert Na(t)!=0
  N=Na.compose(t*T)/Na(t); DD=(2-T)**power
  assert N.degree()==5 and N(1)==DD(1)==1 and N(0)==0
  Harm,re=divmod(N-T*T*(2-T)*DD,T*(T-1))
  assert re==0 and Harm.degree()==3 and Harm.gcd(Harm.derivative()).degree()==0 and Harm.gcd(T*(T-1)*(T-2)*DD*N).degree()==0
  deg=lcm(*(g.degree()for g,e in Harm.factor()[1]))
  F=fq_default_ctx(prime,deg,var='z');Z=fq_default_poly_ctx(F)
  Nr=lift(F,Z,N);DR=lift(F,Z,DD);h=lift(F,Z,Harm)
  hs=h.roots();assert len(hs)==3 and all(mult==1 for _,mult in hs)
  for ((S,_),(R,_)) in permutations(hs,2):
   check(S,R,F,Z,Nr,DR,h);count+=1
 assert count==30
 print(f'Multiplicity {power+1}: 30 guarded early harmonic pairs; no original eighth/ninth pair.',flush=True)
