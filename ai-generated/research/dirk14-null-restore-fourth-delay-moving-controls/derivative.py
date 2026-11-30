"""Outward derivatives on the frozen, genuinely paid lower solution."""
import runpy
from contextlib import redirect_stdout
from io import StringIO

from sympy import Poly as SPoly, fraction

from circuit import B,RESEARCH,circuit,guard,mat,nz,var

with redirect_stdout(StringIO()):
    ref=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay-projected-ninth"/"replay.py"))
RE=ref["S"]
base=ref["f"]
baseq=RE["H0"]
_,_,eps,_,_=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay"/"replay.py"))["symbolic"]()
n,d=fraction(eps)
vv=RE["vv"]
def ev(p):
    q=B(0)
    for t in SPoly(p,baseq.vv).all_coeffs():
        q=q*vv+B(str(t))
    return q
e=ev(n)/ev(d)
ss=1-base.f.xb
aa=(1-base.f.st)/ss
box=[B("1/2"),B("1/5"),vv,e,aa,ss,base.e,base.fill[2]]
F=circuit(*(var(b,i) for i,b in enumerate(box)))
assert all(0 in v.v for v in F.low)
J0=mat([v.ds[2:] for v in F.low])
J1=mat([v.ds[:2] for v in F.low])
nz(J0.det())
J=J0.solve(-J1)
C=[F.c,F.ah]
M=mat([x.ds[:2]for x in C])+mat([x.ds[2:]for x in C])*J
nz(M.det())
print("live actual lower 6x6 determinant:",J0.det().str(12))
print("regular ninth tangent wrt actual r,u:",*[x.str(12) for x in M])
print("live regular ninth tangent determinant:",M.det().str(12))
print("certified anchor still has two unpaid residuals:",*[guard(x).str(8) for x in C])
