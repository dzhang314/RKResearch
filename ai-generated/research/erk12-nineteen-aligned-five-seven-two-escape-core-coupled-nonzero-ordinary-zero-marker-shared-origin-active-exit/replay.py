#!/usr/bin/env python3
# Shared origin and active literal origin: all multipliers.
from flint import fmpz_mod_poly_ctx, fq_default_ctx,fq_default_poly_ctx
from itertools import permutations,product
from math import lcm
from collections import Counter
prime=1609; C=fmpz_mod_poly_ctx(prime); X0=C.gen(); D5=C([-1,20,-120,300,-330,132]); roots=sorted((a for a,m in D5.roots()),key=int)
def lift(F,Z,P):return Z([F(int(c))for c in P.coeffs()])
def check(F,Z,N,D,S,R):
 X=Z.gen();zero=Z(0);f=lambda X:X*X*(2-X)
 e=S+R;j=S*R;q2=4-2*e+j;u=7*e-3*j-16
 assert u!=0 and q2!=0 and j!=0
 RR=f(X)+2*X*(X-1)*(X-2-u)/u;q=6*q2*X/u
 wh=lambda X,V:(-X**3*(3*X*X-15*X+20)+(14-3*X*X-3*X)*V)/12
 W=D*wh(X,Z(0))+(wh(X,Z(1))-wh(X,Z(0)))*N
 E=N*N-N*D*RR-q*D*W
 cut=(X-1)*(X-S)*(X-R)
 U,r=divmod(E,cut);assert r==0
 assert U.degree()==8-cut.degree()
 assert U.gcd((N-f(X)*D)*D*X*(X-1)*(X-2)*(X-S)*(X-R)).degree()==0
 lead=(3*e-6)*X-3*j; part=3*j*(X-2)
 M=sum((U[i]*part**i*lead**(U.degree()-i)for i in range(U.degree()+1)),zero)
 assert U.gcd(M).degree()==0
out=Counter()
for a in roots:
 t=a/2;P=D5//(X0-a);N=P.compose(t*X0)/P(t)
 for v,D in enumerate([C(1),2-X0,X0],1):
  H,r=divmod(N-X0*X0*(2-X0)*D,X0-1);assert r==0
  assert H.degree()==3 and H.gcd(H.derivative()).degree()==0 and H.gcd(X0*(X0-1)*(X0-2)*D).degree()==0
  degree=lcm(*(q.degree()for q,m in H.factor()[1]))
  F=fq_default_ctx(prime,degree,var='z');Z=fq_default_poly_ctx(F)
  n,d,h=[lift(F,Z,P)for P in [N,D,H]]
  rs=h.roots();assert len(rs)==3
  for (S,_),(R,_) in permutations(rs,2):
   check(F,Z,n,d,S,R);out[v]+=1
assert out=={1:30,2:30,3:30}
print('All 90 fixed profiles: harmonic guards and exact homogeneous secant projections passed.',flush=True)

from sympy import QQ, GF, Poly, CRootOf, symbols
from sympy.polys.rings import ring
from functools import reduce
def model(K,a):
 J,r=ring('j',K); XR,x=ring('x',K)
 t=K.quo(a,K(2)); D5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 assert D5.evaluate(x,a)==K.zero and a!=K.zero
 out=D5.exquo(x-a)
 N=sum((c*t**i[0]*x**i[0]for i,c in out.items()),XR.zero)
 N=N/N.evaluate(x,K.one);f=x*x*(2-x)
 H=(N-f).exquo(x-1)
 A,B,C,H0=(H[(i,)]for i in [3,2,1,0])
 H2=H.evaluate(x,K(2));assert H0!=K.zero and H2!=K.zero and A!=K.zero
 HD=H+A*f
 if HD.degree()==2:
  k=HD[(2,)];e=-HD[(1,)]/k;j=HD[(0,)]/k
  Q2=4-2*e+j;U0=7*e-3*j-16
  assert Q2!=K.zero
  dp=-A;DD=1+dp*(x-1);gn=20-8*e+3*j
  c=(4*(1+dp)-gn*k/2)/(2*dp)-4
  s=(-6*j-(3*e-6)*c)/(2*(3*e-6)-3*j);pp=2*s+c
  A0=(-10*e+9*j/2+20)*x*x+(25*e-21*j/2-52)*x-j
  P=2*x**3*DD*DD+x*k*DD*A0+U0*(x-1)*(x*x-e*x+j)*k*k
  assert P.rem(x*x-s*x+pp)!=XR.zero
 else:assert HD.degree()<2
 Ch=C/H0;K2=-H2/H0
 L=K2*r*r-(1+2*Ch)*r*(2-r)-2*(2-r)
 Zn=r;Jn=4*r*(2-r);En=-4*(Ch*r+1)*(2-r)
 w=-4*r*r*(2-r)/H0
 D=[(1+A)*w-L,L-A*w]
 Q2=4*L-2*En+Jn;Un=7*En-3*Jn-16*L;gn=20*L-8*En+3*Jn
 a0=3*En-6*L;b0=-3*Jn;c0=-6*Jn
 aa0=gn*r/2;aa1=2*D[0]-gn/2;aa2=2*D[1]
 bb0=2*r;bb1=-r-2;bb2=J.one
 aa=aa1*bb2-aa2*bb1;bb=aa0*bb2-aa2*bb0;cc=aa1*bb0-aa0*bb1
 det=a0*bb-b0*aa;PP=c0*bb-b0*cc;SS=a0*cc-c0*aa
 return J,r,L,En,Jn,Zn,D,Un,Q2,det,PP,SS
def raw(K,a):
 J,r,L,e,j,Z,D,U,guardq,det,P,S=model(K,a)
 assert L!=0 and det!=0 and P!=0 and S!=0
 def add(X,Y):
  return [(X[i] if i<len(X) else J.zero)+(Y[i] if i<len(Y) else J.zero) for i in range(max(len(X),len(Y)))]
 def scl(X,t):return [x*t for x in X]
 def mul(X,Y):
  out=[J.zero]*(len(X)+len(Y)-1)
  for i,c in enumerate(X):
   for k,u in enumerate(Y):out[i+k]+=c*u
  return out
 H=[-Z,J.one]
 Q=[j,-e,L]
 G0=[-j,25*e-21*j/2-52*L,-10*e+9*j/2+20*L]
 E=add(add(scl([J.zero,J.zero,J.zero]+mul(D,D),2),[J.zero]+mul(mul(H,D),G0)),scl(mul(mul([-J.one,J.one],Q),mul(H,H)),U))
 while len(E)>6 and E[-1]==0:E.pop()
 assert len(E)==6
 # The exact forbidden factors in this calculation.
 guard=L*j*guardq*U*Z*(Z-2)*(e*e-4*j*L)
 def deflate(P,G):
  assert P!=0 and G!=0
  while True:
   h=P.gcd(G)
   if h.degree()==0:return P
   P=P.exquo(h)
 sg=[deflate(g,guard)for g in (det,P,S)]
 den=det
 gg=den.gcd(S).gcd(P)
 den=den.exquo(gg);P=P.exquo(gg);S=S.exquo(gg)
 uv=[(J.one,J.zero),(J.zero,J.one)]
 for i in range(2,6):
  u,v=uv[-1];uv.append((-P*v,den*u+S*v))
 assert len(E)==6
 cc=[]
 for k in range(2):
  z=(E[0] if k==0 else E[1])*den**4
  for i in range(2,6):z+=E[i]*uv[i][k]*den**(5-i)
  cc.append(deflate(z,guard*den))
 return sg,cc


from flint import fmpz_mod_poly_ctx
p=1609;G=GF(p);U=fmpz_mod_poly_ctx(p);D5=U([-1,20,-120,300,-330,132])
assert sorted((int(a),m)for a,m in D5.roots())==[(256,1),(464,1),(805,1),(1146,1),(1354,1)]
def red(v):
 assert G(v.denominator)!=G.zero
 return G(v.numerator)/G(v.denominator)
def phi(a,c):
 v=G.zero
 for d in c.to_list():v=v*G(a)+red(d)
 return v
x=symbols('x');P=Poly(66*x**4-132*x**3+84*x*x-18*x+1,x);assert P.is_irreducible
F=QQ.algebraic_field(CRootOf(P.as_expr(),0))
for K,a,places in [(QQ,QQ(1,2),[805]),(F,F.unit,[256,464,1146,1354])]:
 S,R=raw(K,a)
 assert [q.degree()for q in S]==([3,0,3]if K==QQ else [3,1,3])
 assert [q.degree()for q in R]==[14,16]
 for d in places:
  def val(p):
   coef=[p.get((i,),K.zero)for i in range(p.degree()+1)]
   return U([int(red(c)if K==QQ else phi(d,c))for c in coef])
  SG=[val(q)for q in S]; RR=[val(q)for q in R]
  assert [q.degree()for q in SG]==[q.degree()for q in S]
  assert [q.degree()for q in RR]==[q.degree()for q in R]
  assert SG[0].gcd(SG[1]).gcd(SG[2]).degree()==0 and RR[0].gcd(RR[1]).degree()==0
  print(f'Place {d}: exact singular and regular extra-pole exits, including the harmonic degree drop.',flush=True)
