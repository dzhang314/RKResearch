"""Exact quotient degrees for both returned triple covectors."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for rec in here.joinpath("prior.sha256").read_text().splitlines():
    h,n=rec.split()
    p=here.parent/n
    if not p.is_dir():p=R/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for t in m.decode().splitlines():
        g,f=t.split()
        assert sha256((p/f).read_bytes()).hexdigest()==g
X,Y,r=S.symbols("X Y r")
M=X**4+sum(u*X**i for i,u in enumerate(S.symbols("m0:4")))
N=(X-r)*M
q=S.symbols("q0:5")
Q=sum(v*X**i for i,v in enumerate(q))
F=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),Y)
assert S.expand(F.nth(4)-Q)==0
assert S.expand(F.nth(3)-Q*M.coeff(X,3)-(X-r)*Q+q[4]*N)==0
V=Q+S.Symbol("q5")*X**5
FV=S.Poly(S.cancel((V.subs(X,Y)*N-V*N.subs(X,Y))/(X-Y)),Y)
assert S.expand(FV.nth(4)-V+V.coeff(X,5)*N)==0
print("five-node exact top degree with nodal moment, including added gamma N")
I=lambda p:sum(v/(i+1)for (i,),v in S.Poly(p,X).terms())
J={j:S.Poly(S.jacobi(j,0,1,2*X-1),X).monic().as_expr()for j in (4,5,6)}
assert all(I(X**(i+1)*J[j])==0 for j in J for i in range(j))
assert S.gcd(J[4],J[5])==S.gcd(J[5],J[6])==1
L=X**4+sum(v*X**i for i,v in enumerate(S.symbols("l0:4")))
A,B=S.symbols("A B")
assert S.expand(I(X*L*J[5]*(A+B*X))-B*I(X*J[5]**2))==0
assert I(X*J[5]**2)>0
print("actual third-coefficient obstruction with positive X norm",I(X*J[5]**2))
