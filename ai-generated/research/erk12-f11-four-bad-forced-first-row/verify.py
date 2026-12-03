"""Exact separate X-weighted Jacobi and degree-six Bezout arithmetic."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

d=Path(__file__).resolve().parent
p=d.parent/"erk12-f11-four-bad-aligned-order10"
if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/p.name
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(d/"prior.sha256").read_text().strip()
for l in m.decode().splitlines():
    h,n=l.split()
    assert sha256((p/n).read_bytes()).hexdigest()==h

X,Y=S.symbols("X Y")
I=lambda p:sum(a/(i+1)for (i,),a in S.Poly(p,X).terms())
J=[S.Poly(S.jacobi(i,0,1,2*X-1),X).monic().as_expr()for i in range(7)]
for j in range(1,7):
    assert all(I(X**(k+1)*J[j])==0 for k in range(j))
    assert I(X*J[j]**2)>0
for j in range(1,6):
    d=I(X*J[j]*J[j]);a=I(X**2*J[j]*J[j])/d
    b=d/I(X*J[j-1]*J[j-1])
    assert b>0 and S.expand(J[j+1]-(X-a)*J[j]+b*J[j-1])==0
assert S.gcd(J[5],J[6])==1
L=X**4+sum(a*X**i for i,a in enumerate(S.symbols("l0:4")))
assert S.expand(I(X*X*L*J[5])-I(X*J[5]**2))==0
print("positive X weight: exact consecutive J5/J6 recurrence and nonzero constant-case norm")

q=S.symbols("q0:6"); n=S.symbols("n0:8")+(S.Integer(1),)
Q=sum(v*X**i for i,v in enumerate(q));N=sum(v*X**i for i,v in enumerate(n))
bez=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),X,Y)
coeff=sum(v*X**i for (i,j),v in bez.terms()if j==6)
assert S.expand(coeff-(n[7]+X)*Q)==0
assert bez.degree(Y)<=7
print("degree-six exact Bezout coefficient (X+n7)Q verified for all monic N8 and Q in P5")
