"""Five-offsite pure numerator degrees and actual local determinant."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for rec in here.joinpath("prior.sha256").read_text().splitlines():
    h,n=rec.split()
    d=here.parent/n
    if not d.is_dir():d=R/n
    m=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for l in m.decode().splitlines():
        g,f=l.split()
        assert sha256((d/f).read_bytes()).hexdigest()==g
X,Y=S.symbols("X Y")
q=S.symbols("q0:5")
Q=sum(v*X**i for i,v in enumerate(q))
N=X**5+sum(v*X**i for i,v in enumerate(S.symbols("n0:5")))
B=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),Y)
assert S.expand(B.nth(4)-Q)==0
assert S.expand(B.nth(3)-(X+N.coeff(X,4))*Q+q[4]*N)==0
print("actual five-offsite leading coefficients include the paid extra scalar nodal moment")
a,b,t=S.symbols("a b t")
va=a*a/2
vb=b*b*(3*a-2*b)/(2*a)
xb=(b*b/2-vb)/a
ell=a*(t-a)/(3*a-2*b)
sa=1-a*a/2
sb=(a**3*xb+vb-b**4/4)/vb
s=sa+(sb-sa)*(t-a)/(b-a)
M=S.Matrix([[a,b,1,t*t/2],[a*a,b*b,2*a/3,t**3/3],[va,vb,-ell,0],[a**3,b**3,1-s,t**4/4]])
assert S.cancel(M.det(method="domain-ge")-a*a*b*t*t*(t-a)*(a-b)*(t-b)**2/(4*(3*a-2*b)))==0
assert S.factor((va*xb).subs(b,3*a/2))==9*a**3/16
print("original four-feature determinant paid without a smaller pivot, including exact zero-v_b branch")
