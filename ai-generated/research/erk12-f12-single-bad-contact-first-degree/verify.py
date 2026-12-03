"""Actual pure degree test and true signed contact sums."""
from hashlib import sha256
from pathlib import Path
from os import environ
from fractions import Fraction as F
from math import prod
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for rec in (here/"prior.sha256").read_text().splitlines():
    a,n=rec.split()
    p=here.parent/n
    if not p.is_dir():p=R/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==a
    for ln in m.decode().splitlines():
        h,f=ln.split()
        assert sha256((p/f).read_bytes()).hexdigest()==h

X,Y,z,h=S.symbols("X Y z h")
N0=X**6+sum(u*X**j for j,u in enumerate(S.symbols("n0:6")))
N=(X-z)*N0
Q=sum(u*X**j for j,u in enumerate(S.symbols("q0:5")))
D=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),Y)
assert D.degree()==6 and S.expand(D.nth(6)-Q)==0
delta=D.as_expr()-Q*N0.subs(X,Y)
assert S.Poly(delta,Y).degree()==5
assert S.expand(S.Poly(delta,Y).nth(5)-(X-z)*Q)==0
assert S.expand(S.Poly(delta,Y).nth(4)-(X-z)*(X+N0.coeff(X,5))*Q)==0
print("actual seven-label divided numerator minus top six-offsite cardinal: coefficients 5 and 4")

I=lambda p:sum(v/(j+1)for (j,),v in S.Poly(p,X).terms())
J={j:S.Poly(S.jacobi(j,0,1,2*X-1),X).monic().as_expr()for j in (4,5,6)}
assert all(I(X**(i+1)*J[j])==0 for j in J for i in range(j))
assert S.gcd(J[4],J[5])==1
alpha=I(X**2*J[5]**2)/I(X*J[5]**2)
beta=I(X*J[5]**2)/I(X*J[4]**2)
assert beta>0 and S.expand(J[6]-(X-alpha)*J[5]+beta*J[4])==0
a,b=S.symbols("a b")
L3=X**3+sum(u*X**j for j,u in enumerate(S.symbols("l0:3")))
assert S.expand(I(X*J[5]*(a+b*X)*X*L3)-b*I(X*J[5]**2))==0
assert I(X*J[5]**2)>0
print("positive weight X recurrence and genuine fourth coefficient B times norm",I(X*J[5]**2))

nodes=list(map(F,("-4/3","-2/5","1/12","1/5","5/8","13/16")))
z0=F(2,7)
assert sum(1/((t-z0)*prod(t-u for u in nodes if u!=t))for t in nodes)==-1/prod(z0-u for u in nodes)
allnodes=nodes+[z0]
assert sum((t-z0)/(prod(t-u for u in allnodes if u!=t)) for t in allnodes)==0
p,d,m,u,w,l=S.symbols("p delta mu U b lambda")
J0=d+(p+d)*w/l
assert S.expand(((p+d)*(u-w/l*m)+J0*m).subs(p,0)-d*(u+m))==0
print("separate signed old/raw contact weight and exact p=0 repair identity")
