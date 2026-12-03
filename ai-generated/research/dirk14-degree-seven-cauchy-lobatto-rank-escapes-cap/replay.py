from flint import nmod_poly as P
from itertools import permutations
from math import prod
import sympy as S
p=1237
roots=[184,435,507,731,803,1054]
assert S.isprime(p) and set(roots).isdisjoint({0,1}) and len(set(roots))==6
X=S.Symbol("X")
Q=[X*(X-1)*(5*X*X-5*X+1),X*(X-1)*(14*X**3-21*X*X+9*X-1),
   -120*X*(X-1)*(X-S.Rational(1,2)),X**6-X-S.Rational(15,7)*X*(X-1)]
mod=lambda c:int(c.p)*pow(int(c.q),-1,p)%p
cv=lambda f:P([mod(S.Poly(f,X).nth(j))for j in range(S.Poly(f,X).degree()+1)],p)
PP=list(map(cv,Q))
JJ=[cv(S.Poly(P,X).integrate().as_expr())for P in Q]
hp=lambda P:P.__class__([sum(int(P[j])*pow(j-k,-1,p)for j in range(k+1,P.degree()+1))%p
                          for k in range(P.degree())],p)
H=list(map(hp,PP));K=list(map(hp,JJ))
Jac=S.Poly(S.jacobi(6,1,1,2*X-1),X).monic().as_expr()
assert cv(Jac)==prod(P([-r,1],p)for r in roots)

# Generic cofactor specialization, before any finite-place reduction.
r=S.Symbol("r")
aa,bb,cc,dd=S.symbols("a0 b0 c0 d0")
LP=sum(t*q for t,q in zip((aa,bb,cc,dd),Q,strict=True))
def HQ(q):return S.Poly(q-q.subs(X,r),X).exquo(S.Poly(X-r,X)).integrate().eval(1)
CL=HQ(LP)
LR=LP.subs(X,r)
def star(q):return S.expand(CL*q.subs(X,r)-LR*HQ(q))
F0,F1=map(star,Q[:2])
G0,G1=[star(S.Poly(f,X).integrate().as_expr())for f in Q[:2]]
A0=S.Poly(G0*F1-G1*F0,r).exquo(S.Poly(r*r*(r-1)**2,r))
assert A0.degree()==3 and S.expand(A0.LC()+dd*(168*cc-5*dd)/7560)==0
print("Original cleared pilot has exactly the generic cubic quotient after the two guarded endpoint factors.")
def det(Columns):
 n=len(Columns)
 return sum((-1)**sum(h[i]>h[j]for i in range(n)for j in range(i+1,n))*
            prod(Columns[i][h[i]]for i in range(n))for h in permutations(range(n)))
T=P([0,1],p)
E=lambda z:[int(L(z))for L in PP]
J=lambda z:[int(L(z))for L in JJ]
n=0
for a,s,z in permutations(roots,3):
 lam=pow(1-a,-1,p)
 u,v=(1-s)*lam%p,(1-z)*lam%p
 assert len(set((0,1,u,v)))==4
 U,V,Ju,Jv=E(u),E(v),J(u),J(v)
 L=det([PP,U,V,Jv]);C=det([H,U,V,Jv])
 F=[C*x-L*y for x,y in zip(PP,H,strict=True)]
 G=[C*x-L*y for x,y in zip(JJ,K,strict=True)]
 A=G[0]*F[1]-G[1]*F[0]
 W=[F[0]*gi-G[0]*fi for gi,fi in zip(G,F,strict=True)]
 B=det([F,U,W,Ju])
 b7=T*prod(T-(1-x)*lam%p for x in roots)
 D=C*b7-L*hp(b7)
 A0,AR=divmod(A,T**2*(T-1)**2)
 assert AR.is_zero()
 B0,BR=divmod(B,T**2*(T-1)**2)
 assert BR.is_zero()
 D0,DR=divmod(D,T*(T-1))
 assert DR.is_zero()
 gg=[L.gcd(C),A0.gcd(B0),A0.gcd(D0)]
 assert tuple(f.degree()for f in (L,C,A0,B0,D0))==(6,5,3,8,3)
 assert all(g==P([1],p)for g in gg)
 n+=1
assert n==120
print("All 120 split ordered triples: live leading L,A0 and gcd=1 for C modulo L and both rank numerators modulo A0.")
