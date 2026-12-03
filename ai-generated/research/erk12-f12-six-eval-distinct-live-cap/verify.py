"""Exact polynomial sign and degree checks for the F12 marked dispatch."""
from hashlib import sha256
from pathlib import Path
from os import environ
from fractions import Fraction as F
from math import prod
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for r in (here/"prior.sha256").read_text().splitlines():
    h,n=r.split()
    d=here.parent/n
    if not d.is_dir():d=R/n
    m=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for t in m.decode().splitlines():
        g,f=t.split()
        assert sha256((d/f).read_bytes()).hexdigest()==g

X,Y,h,z,xi=S.symbols("X Y h z xi")
I=lambda p:sum(q/(j+1)for (j,),q in S.Poly(p,X).terms())
w=X*(1-X)
J={j:S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in [4,5,6]}
b=S.cancel(I(w*J[5]**2)/I(w*J[4]**2))
assert b>0
assert S.expand(J[6]-(X-S.Rational(1,2))*J[5]+b*J[4])==0
assert S.gcd(J[4],J[5])==1
assert I(X*J[5])*J[5].subs(X,1)==I(X*J[5]**2)>0
for j in J:
    assert all(I(w*X**k*J[j])==0 for k in range(j))
print("exact positive w Jacobi recurrence, no consecutive common root, terminal integral",I(X*J[5]))

L3=X**3+sum(a*X**i for i,a in enumerate(S.symbols("l0:3")))
L=(X-z)*L3
K=X*(X-h)*L
N=X**7+sum(a*X**i for i,a in enumerate(S.symbols("n0:7")))
p=(X-1)*(X-z)
v=sum(a*X**i for i,a in enumerate(S.symbols("s0:5")))
Q=p*v
at=lambda f,t:f.subs(X,t)
Iz=I(X*(X-h)*L3)
G=I(X*(X-h)*L3*N)+xi
AN=I(X*(X-h)*L3*(N-at(N,z)))+xi
assert S.expand(G-AN-at(N,z)*Iz)==0
A=S.cancel(K*(Q-at(Q,Y))/(X-Y))
base=-w*(X-h)*L3*v
ind2=S.cancel(K*Q/(X-z)**2)
ind1=S.cancel(-K*at(S.diff(Q,X),z)/(X-z))
assert S.expand(ind2-base)==0
assert S.expand(ind1+(z-1)*at(v,z)*X*(X-h)*L3)==0
assert S.expand(A.subs(Y,z)-(X-z)*base)==0
assert S.expand(S.diff(A,Y).subs(Y,z)-ind1-ind2)==0
g,n,s,e,k=S.symbols("g n s e k")
assert S.expand((z-1)*s*(g-n*Iz)-n*(-k-(z-1)*s*Iz)-(z-1)*(s-e)*g
                -n*k-(z-1)*e*g)==0
print("six-old cardinal numerator and independently checked two-term derivative; signed mismatch cancellation")

q=[S.Symbol("q"+str(j))for j in range(7)]
Q=sum(a*X**j for j,a in enumerate(q))
D=S.Poly(S.cancel((at(Q,Y)*N-Q*at(N,Y))/(X-Y)),Y)
assert D.degree()==6
assert S.expand(D.nth(6)-Q)==0
# div factor used in the exact aligned spike; all remaining
# signed terms are the positive-w Jacobi moment of L times a linear polynomial.
for p in [(X-1),(X-1)*(X-z)]:
    f=S.cancel((p-at(p,Y))/(X-Y))
    assert S.degree(f,X)<=1
    assert S.factor(at(f,1)-at(p,Y)/(Y-1))==0
    assert S.factor(I(X*L*f*J[5])-at(L*f,1)*I(X*J[5]))==0
print("seven-node Bezout top coefficient and both exact aligned terminal-spike forms")

nodes=list(map(F,("-4/3","-2/5","1/12","1/5","5/8","13/16","7/5","1","-1/2","1/10","4/5")))
assert len(nodes)==len(set(nodes))==11
den=lambda v:prod(v-u for u in nodes if u!=v)
assert [sum(v**i/den(v)for v in nodes)for i in range(11)]==[0]*10+[1]
z0=F(2,7)
assert sum((v**5-2*v**2+1)/(v-z0)/den(v)for v in nodes)==-(z0**5-2*z0**2+1)/prod(z0-v for v in nodes)
for j in (1,2):
    sq=S.Poly(I(X*(1-X)**j*(X-h)**2),h)
    aa,bb,cc=sq.all_coeffs()
    assert aa>0 and 4*aa*cc-bb*bb>0
print("eleven-site residual/cardinal degrees, and both strictly positive signed-ratio terminal tests")
