from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from math import prod
from os import environ
from pathlib import Path
from runpy import run_path

root=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parents[1]))
p=root/"dirk14-fourteen-old-degree-nine-seven-measured"/"replay.py"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="4875b07f20fbcb5a63a92351040423be1df462915ccea56413a7851091c8dae6"
for line in p.with_name("SHA256SUMS").read_text().splitlines():
    digest,name=line.split(maxsplit=1)
    assert sha256(p.with_name(name).read_bytes()).hexdigest()==digest
out=StringIO()
with redirect_stdout(out):
    r=run_path(str(p))
assert out.getvalue()==p.with_name("expected.txt").read_text()
b,Z,O,dot,ev=[r[k]for k in ("bb","Z","O","dot","ev")]
# The shifted (1,1)-Jacobi polynomial, up to scalar.
J=[1,-27,225,-825,1485,-1287,429]
for j in range(6):
    assert sum(F(c,(i+j+2)*(i+j+3))for i,c in enumerate(J))==0
print("Degree-six polynomial: all six original X(1-X) moments vanish exactly.")
# Literal cofactor test of the general polynomial-filtration identity.
xx=[F(j,15)for j in range(1,13)]
w=[1/prod(x-y for j,y in enumerate(xx)if j!=i)for i,x in enumerate(xx)]
M=[sum(v*x**k for v,x in zip(w,xx,strict=True))for k in range(23)]
assert M[:11]==[0]*11 and M[11]==1
for n in range(1,12):
    # Columns n..11 in increasing order, rows 11-n..0.  Unit upper triangular.
    S=[[M[k+j]for k in range(n,12)]for j in reversed(range(12-n))]
    for i,L in enumerate(S):
        assert L[i]==1 and not any(L[:i])
print("Twelve-site cofactor filtration: unit triangular quotient blocks verified for sizes 1 through 11.")
for E in r['BANKS']:
    xs=E["X"];C=E["C"];A=E["A"]
    sig=[dot(A[i],[x**6 for x in C])-C[i]**7/7 for i in r['measured']]
    # The two physical print coordinates are in the *unchanged first twelve*.
    assert r['measured'][2:4]==[9,10]
    x,z=xs[2:4];px,pz=sig[2:4]
    jx=(O-x)*ev(J,x);jz=(O-z)*ev(J,z)
    assert b(".6724")<x<b(".6725") and b(".2825")<z<b(".2827")
    assert px>b(".0000139") and pz>b(".0000030")
    assert 0 not in jx and 0 not in jz
    assert b(".221")<pz/px<b(".223") and b("2.626")<jz/jx<b("2.628")
    assert 0 not in (pz*jx-px*jz)
    print(f"Embedding {E['B']['tag']}: original rows 10 and 11 give ratio in (0.221,0.223); required Jacobi ratio in (2.626,2.628).")
