#!/usr/bin/env python3
"""Check the scalar contact lemma and the actual first-four spanning example."""
from pathlib import Path
import contextlib
import io
import runpy
import sys
from hashlib import sha256
import sympy as S

d, ell = S.symbols("d ell", nonzero=True)
m = [S.S.One]
for j in range(5):
    m.append(S.cancel(m[-1] * ell * (j + 2) / (d + j + 2)))
M = S.Matrix([[m[i + j] for j in range(3)] for i in range(3)])
expected = (24*d**2*(d+1)*ell**6 /
            ((d+2)**3*(d+3)**3*(d+4)**2*(d+5)))
assert S.cancel(M.det() - expected) == 0
print("Generic 3 by 3 signed Hankel determinant verified exactly.")

# For d=-k, the first nonzero moment is m_{k-1}; these
# are representatives normalized to that moment equal to 1.
for k, rows, expected in [
    (2, (0,1,2), -ell**3),
    (3, (0,1,2), -1),
    (4, (1,2,3), -1),
]:
    m = [S.S.Zero]*(k-1)+[S.S.One]
    while len(m) < 6:
        j=len(m)-1
        m.append(m[-1]*ell*S.Rational(j+2,j+2-k))
    assert all((j+2-k)*m[j+1] == (j+2)*ell*m[j]
               for j in range(5))
    D = S.Matrix([[m[i+j] for j in range(3)] for i in rows]).det()
    assert S.expand(D - expected) == 0
print("All d=-2,-3,-4 exceptional full-rank minors verified exactly.")

T,c,s,r,u,v=S.symbols("T c s r u v")
Q=u+v*T
P=(1+u)*c*(T-s)+v*c/(1+c)*(T+c*s)*(T-s)-(T-r)*Q
p=S.Poly(S.expand(P),T)
assert S.cancel(p.nth(2)+v/(1+c)) == 0
p=S.Poly(S.expand(P.subs(v,0)),T)
assert p.nth(1)==c*u+c-u
assert S.expand(p.nth(0) - (u*r-c*(1+u)*s))==0
M0,N0=S.symbols("M0 N0")
N1=M0+r*N0
N2=M0+r*N1
assert S.expand(N2-2*N1+N0-(r-1)*(M0+(r-1)*N0))==0
print("Contact elimination coefficients and the d=-5 moment identity verified exactly.")

base = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/"erk12-distinct-old-clocks-five-contact-grade-six"
src=base/"replay.py"
assert sha256(src.read_bytes()).hexdigest()=="f79807f60e27bf55ff4602d6cd3779cb1bfe7b8c50ff4a15ddef5ef52a3e0f58"
with contextlib.redirect_stdout(io.StringIO()):
    e=runpy.run_path(str(src))
n,tr,alltr,p5,T0,id0,one,zero,interp,matd,FF,Rc=[e[x]for x in (
    'n','tr','alltr','p5','T0','id0','one','zero','interp','matd','FF','Rc')]
beta=FF.convert(Rc.LC())
# Only the four original designated donor rows are used here.
ids=id0[:4]
V=[]
for t in alltr(6):
    k=n(t)
    def defect(i):
        pure=(one-T0[i])**(k-1) if k>1 else one
        return p5(t)[i]-pure
    assert defect(0)==zero
    pb=[one if j==k-1 else zero for j in range(6)]
    exc=[defect(i)for i in [1,2,3,7]]
    vals=[defect(i)/(beta*(one-T0[i]))for i in ids]
    cc=interp(vals[:3],[T0[i]for i in ids[:3]])
    assert all(sum((q*T0[i]**j for j,q in enumerate(cc)),zero)==v
               for i,v in zip(ids,vals))
    V.append(pb+exc+cc)
assert [matd(V[:len(alltr(k))]).rank()for k in (4,5,6)]==[6,9,13]
ix=matd(V).transpose().rref()[1]
assert ix==(0,1,2,3,4,7,8,11,13,17,22,28,31)
assert matd([V[i]for i in ix]).det()
print("The existing distinct-old-clock example has actual formal rank 13 before the fifth designated row, in both real embeddings.")
