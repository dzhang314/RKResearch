#!/usr/bin/env python3
# Extra nonfixed root; exactly one physical six/seven at the second host.
from sympy import QQ, GF, Poly, CRootOf, sqrt, symbols
from sympy.polys.rings import ring
def off(K,a,b):
 R,U=ring('u',K); L,X=ring('x',K)
 t=a/2;B=b/t
 raw=(X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)).exquo((X-a)*(X-b))
 N=sum((v*t**i[0]*X**i[0]for i,v in raw.items()),L.zero)
 N=N/N.evaluate(X,K.one)
 H=(N-X*X*(2-X)).exquo(X*(X-1))
 A,B0,C0=(H[(i,)]for i in [2,1,0])
 hn=sum((v*U**i[0]for i,v in H.items()),R.zero)
 Ld=U*(2-U); D=[Ld-hn,hn]
 a1=A*Ld+hn;c1=-C0*(2-U)
 E=B+U;J=B*U;gam=20-8*E+3*J
 v2=2*D[1]
 v1=2*(D[0]-B*D[1])-gam*a1/2
 v0=-2*B*D[0]-gam*c1/2
 t2=a1;t1=c1-2*a1;t0=-2*c1
 AA=v1*t2-v2*t1;BB=v0*t2-v2*t0;CC=v1*t0-v0*t1
 A0=3*E-6;B1=-3*J;C1=-6*J
 det=A0*BB-B1*AA
 pp=C1*BB-B1*CC; ss=A0*CC-C1*AA
 def mul(X,Y):
  W=[R.zero]*(len(X)+len(Y)-1)
  for i,c in enumerate(X):
   for j,d in enumerate(Y):W[i+j]+=c*d
  return W
 def add(X,Y):
  W=[R.zero]*max(len(X),len(Y))
  for i,c in enumerate(X):W[i]+=c
  for j,d in enumerate(Y):W[j]+=d
  return W
 def scl(X,c):return [v*c for v in X]
 Nv=[R(N[(i,)])if (i,) in N else R.zero for i in range(5)]
 vv=7*E-3*J-16;q2=4-2*E+J
 qp=[R.zero,6*q2]
 Rr=add(scl([R.zero,R.zero,2*R.one,-R.one],vv),scl([R.zero,2+vv,-3-vv,R.one],2))
 Wn=scl(add(mul(D,[R.zero,R.zero,R.zero,-20*R.one,15*R.one,-3*R.one]),scl(mul(Nv,[14*R.one,-3*R.one,-3*R.one]),Ld)),K(1)/12)
 Y=add(add(scl(mul(Nv,Nv),vv*Ld**2),scl(mul(mul(Nv,D),Rr),-Ld)),scl(mul(mul(qp,D),Wn),-1))
 # Exact removed factor X^2(X−1)(X−u).
 last=[R.zero,R.zero,U,-(1+U),R.one]; Z=Y[:]; QQ=[R.zero]*5
 for i in range(8,3,-1):
  v=Z[i];QQ[i-4]=v
  for k,c in enumerate(last):Z[i-4+k]-=v*c
 assert all(c==0 for c in Z)
 Pr=[(R.one,R.zero),(R.zero,R.one)]
 def st(a,b):
  c=a.gcd(b);return c
 def sat(P,G):
  assert P!=0 and G!=0
  while True:
   q=P.gcd(G)
   if q.degree()==0:return P
   P=P.exquo(q)
 guard=Ld*(U-1)*(U-B)*vv*q2
 SING=[sat(a,guard)for a in [det,pp,ss]]
 gg=det.gcd(pp).gcd(ss)
 D0=det.exquo(gg);P0=pp.exquo(gg);S0=ss.exquo(gg)
 for _ in range(2,5):
  n,c=Pr[-1];Pr.append((-P0*c,D0*n+S0*c))
 FF=[]
 for k in range(2):
  z=QQ[k]*D0**3
  for i in range(2,5):z+=QQ[i]*Pr[i][k]*D0**(4-i)
  FF.append(sat(z,guard*D0))
 return SING,FF

from flint import fmpz_mod_poly_ctx
from itertools import permutations
p=1697;U0=fmpz_mod_poly_ctx(p);D5=U0([-1,20,-120,300,-330,132])
roots=sorted((int(a),m)for a,m in D5.roots());assert roots==[(216,1),(337,1),(849,1),(1361,1),(1482,1)]
def red(v):
 d=int(v.denominator)%p
 assert d!=0
 return int(v.numerator)*pow(d,-1,p)%p
def phi(t,c):
 v=0
 for n in c.to_list():v=(v*t+red(n))%p
 return v
def check(T,theta):
 K=T.ring.domain
 return U0([phi(theta,T.get((i,),K.zero))for i in range(T.degree()+1)])
x=symbols('x');P=Poly(33*x**4-30*x*x+5,x)
assert P.is_irreducible
K4=QQ.algebraic_field(CRootOf(P.as_expr(),2)); A4=(1+K4.unit)/2
a=sqrt((15-2*sqrt(15))/33);b=sqrt((15+2*sqrt(15))/33)
K8=QQ.algebraic_field(a+2*b);assert K8.mod.degree()==8
A8=(1+K8.from_sympy(a))/2;B8=(1+K8.from_sympy(b))/2
mid=pow(2,-1,p);rs=[a for a,m in roots if a!=mid]
cases=[('midpoint first',K4,K4(1)/2,A4,[(mid,b,2*b-1)for b in rs]),
 ('midpoint second',K4,A4,K4(1)/2,[(a,mid,2*a-1)for a in rs]),
 ('reflected',K4,A4,1-A4,[(a,(1-a)%p,2*a-1)for a in rs]),
 ('cross',K8,A8,B8,[(a,b,2*a-1+2*(2*b-1))for a,b in permutations(rs,2)if (a+b)%p!=1])]
for label,K,a,b,places in cases:
 S,F=off(K,a,b)
 assert [q.degree()for q in S]==([3,0,3]if label=='midpoint first'else[3,1,3])
 assert [q.degree()for q in F]==[11,12]
 for ar,br,t in places:
  v=0
  for q in K.mod.to_list():v=(v*t+red(q))%p
  assert v==0 and phi(t,a)==ar and phi(t,b)==br
  AA=[check(q,t)for q in S];BB=[check(q,t)for q in F]
  assert [q.degree()for q in AA]==[q.degree()for q in S] and [q.degree()for q in BB]==[11,12]
  assert AA[0].gcd(AA[1]).gcd(AA[2]).degree()==0 and BB[0].gcd(BB[1]).degree()==0
 print(f'{label}: {len(places)} complete distinct-six/seven extra-factor exclusions.',flush=True)
