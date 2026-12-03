"""Contact interpolation check and exact positive-X nonresonance."""
from hashlib import sha256
from os import environ
from pathlib import Path
from fractions import Fraction as F
from math import prod
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for r in (here/"prior.sha256").read_text().splitlines():
    h,n,*filename=r.split()
    d=here.parent/n
    if not d.is_dir():d=R/n
    m=(d/(filename[0] if filename else "MANIFEST.sha256")).read_bytes()
    assert sha256(m).hexdigest()==h
    for line in m.decode().splitlines():
        g,f=line.split()
        assert sha256((d/f).read_bytes()).hexdigest()==g

X,h,s=S.symbols("X h s")
L=X**3+sum(u*X**j for j,u in enumerate(S.symbols("l0:3")))
K0=X*(X-s)*L
K=(X-h)*K0
ell=S.cancel(K/((X-s)*S.diff(K,X).subs(X,s)))
ell0=S.cancel(K0/((X-s)*S.diff(K0,X).subs(X,s)))
assert S.cancel(ell-(X-h)/(s-h)*ell0)==0
assert ell.subs(X,h)==0
print("true six-site old cardinal has an exact raw-contact zero")

nodes=list(map(F,("-1/2","1/9","1/5","1/2","5/8","7/8","5/4")))
h0=F(1,2)
s0=F(2,3)
den=lambda x:prod(x-y for y in nodes if y!=x)
P0=lambda x:x**4+3*x**2-1
for delta in (F(0),F(-4,7),F(5,3)):
    assert sum((x-h0)*(2+(delta if x==h0 else 0))*P0(x)/den(x) for x in nodes)==0
    assert sum((x-h0)*(2+(delta if x==h0 else 0))*P0(x)/((x-s0)*den(x)) for x in nodes)==-(s0-h0)*2*P0(s0)/prod(s0-x for x in nodes)
print("actual contact spike disappears after multiplying by X-h, including both signed cardinal tests")

I=lambda f:sum(v/(k+1)for (k,),v in S.Poly(f,X).terms())
J={j:S.Poly(S.jacobi(j,0,1,2*X-1),X).monic().as_expr() for j in (4,5,6)}
for j in J:
    assert all(I(X**(k+1)*J[j])==0 for k in range(j))
assert S.gcd(J[4],J[5])==1
alpha=S.cancel(I(X*X*J[5]**2)/I(X*J[5]**2))
beta=S.cancel(I(X*J[5]**2)/I(X*J[4]**2))
assert beta>0 and S.expand(J[6]-(X-alpha)*J[5]+beta*J[4])==0
b=J[5].subs(X,S.Rational(1,2))
assert b!=0
print("positive X weighted monic J5 at the genuine half-clock",b)
