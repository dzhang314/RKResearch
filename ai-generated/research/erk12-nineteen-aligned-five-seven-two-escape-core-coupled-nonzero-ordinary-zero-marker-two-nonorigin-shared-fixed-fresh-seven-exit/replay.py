#!/usr/bin/env python3
# Two nonzero shared roots, fixed profile, distinct actual six and seven.
from sympy import symbols, Rational, expand, cancel, rem, Poly
x,v,e,j=symbols('x v e j');f=x*x*(2-x);Q=x*x-e*x+j
# Reconstruct the corrected five old inputs symbolically with both physical statuses at clock 2.
L0=x*(x-1)*(x-2)*Q
def fit(H,gamma):
 s=rem(expand(H-gamma*f),L0,x)
 A5=Rational(5,4)*Poly(s,x).nth(4)
 P=Poly(expand(s-(x-2)*A5*f/5),x)
 return [P.nth(1),P.nth(2),P.nth(3),gamma-A5/5,A5]
def dot(L):
 B=[x,x*x,x**3,v,x**4+(x-1)*v/5]
 return sum(a*b for a,b in zip(L,B))
delu=(x-1)*v-dot(fit((x-1)*f,1))
rho=(2*x*x+(2-3*e)*x+3*j)/(2*x*(x-2))
E0=x**5-dot(fit(x**5,0))+delu
E1=x*x*v-dot(fit(x*x*f,4))-3*delu
der=(5*e*x*x-4*e*x-6*j*x+6*j-4*x**3+2*x*x)/(4*x)
EI=x*(x-2)*(x-1)*Q+der*(v-f)
assert cancel(E0-rho*(E0+E1)-EI)==0
assert cancel(EI.subs(j,x*(e-x))-(2*x-e)*(x-2)*(v-f)/4)==0
print('Same-clock compatibility coefficient and paired-anchor reduction: exact.',flush=True)
from flint import fmpz_mod_poly_ctx, fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,product
from math import lcm
from collections import Counter
prime=1697; C=fmpz_mod_poly_ctx(prime); X0=C.gen(); D5=C([-1,20,-120,300,-330,132]); rs=D5.roots();assert sorted((int(a),m)for a,m in rs)==[(216,1),(337,1),(849,1),(1361,1),(1482,1)]
roots=sorted((a for a,m in rs),key=int)
def lift(F,Z,P):return Z([F(int(c))for c in P.coeffs()])
def check(F,Z,N,D,b,S,R):
 X=Z.gen();zero=Z(0);f=lambda X:X*X*(2-X)
 e=S+R;j=S*R;q2=4-2*e+j;u=7*e-3*j-16
 assert u!=0 and q2!=0 and j!=0
 RR=f(X)+2*X*(X-1)*(X-2-u)/u;q=6*q2*X/u
 wh=lambda X,V:(-X**3*(3*X*X-15*X+20)+(14-3*X*X-3*X)*V)/12
 W=D*wh(X,Z(0))+(wh(X,Z(1))-wh(X,Z(0)))*N
 E=N*N-N*D*RR-q*D*W
 cut=X*X*(X-1)
 for xx in (S,R):
  if xx!=b:cut=cut*(X-xx)
 U,r=divmod(E,cut);assert r==0
 assert U.degree()==8-cut.degree()
 # Stage8 or 9 at an old slot needs a separately scoped calculation; outside b all are fresh.
 hh=(N-f(X)*D)
 assert U.gcd(hh*D).degree()==0
 assert U.gcd(X*(X-1)*(X-2)*(X-S)*(X-R)*(X-b)).degree()==0
 lead=(3*e-6)*X-3*j; part=3*j*(X-2)
 M=sum((U[i]*part**i*lead**(U.degree()-i)for i in range(U.degree()+1)),zero)
 assert U.gcd(M).degree()==0
 # One b and one off b. The other clock must be the secant partner of b.
 assert M(b)!=0
 # Both at b: the rank of the donor correction against the base equations
 # forces the adjacent tap zero except possibly for one affine special V.
 HH=Z.gen(); kv=b*(b-2)*(b-1)*(b*b-e*b+j)
 dv=(5*e*b*b-4*e*b-6*j*b+6*j-4*b**3+2*b*b)/(4*b)
 line=kv+dv*(HH-f(b))
 sq=HH*HH-HH*RR(b)-q(b)*wh(b,HH)
 assert sq.degree()==2
 if b not in (S,R):assert sq.gcd(line).degree()==0
out=Counter()
for a,b in permutations(roots,2):
 t=a/2;P=(X0*D5)//((X0-a)*(X0-b));N=P.compose(t*X0)/P(t)
 bh=b/t;assert bh not in (0,1,2) and N.degree()==4
 base=(N-X0*X0*(2-X0))//(X0*(X0-1))
 assert base.degree()==2 and 4-20*base[2]-8*base[1]-3*base[0]!=0
 for v,D in enumerate([C(1),(t*X0-a)/(t-a),(t*X0-b)/(t-b)],1):
  H,r=divmod(N-X0*X0*(2-X0)*D,X0*(X0-1));assert r==0
  assert H.degree()==2 and H.gcd(H.derivative()).degree()==0 and H.gcd(X0*(X0-1)*(X0-2)*(X0-bh)*D).degree()==0
  degree=lcm(*(q.degree()for q,m in H.factor()[1]))
  F=fq_default_ctx(prime,degree,var='z');Z=fq_default_poly_ctx(F)
  n,d,h=[lift(F,Z,P)for P in [N,D,H]]
  r=h.roots();assert len(r)==2 and all(m==1 for _,m in r)
  B=F(int(bh))
  for S,R in permutations([z for z,m in r]+[B],2):
   check(F,Z,n,d,B,S,R)
   out[(v,int(S==B or R==B))]+=1
assert out=={(v,qui):([40,80][qui])for v in (1,2,3)for qui in (0,1)}
print('Twenty fixed scale pairs: the generic extra-clock secant constant is never zero.',flush=True)
print('All 360 distinct-six/seven fixed profiles fail at the original eighth/ninth rows.',flush=True)
