from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
from os import environ
from runpy import run_path

J5=[-1,20,-120,300,-330,132]
J6=[1,-27,225,-825,1485,-1287,429]
def expect(q,j):
    return sum(F(c,(i+j+2)*(i+j+3))for i,c in enumerate(q))
assert all(expect(J5,j)==0 for j in range(5))
assert all(expect(J6,j)==0 for j in range(6))
def trim(q):
    while q and not q[-1]:q.pop()
    return q
a,b=list(map(F,J6)),list(map(F,J5))
while b:
    r=a.copy()
    while r and len(r)>=len(b):
        coef=r[-1]/b[-1];shift=len(r)-len(b)
        for i,v in enumerate(b):r[i+shift]-=coef*v
        trim(r)
    a,b=b,r
assert len(a)==1 and a[0]
print("Original Jacobi fifth/sixth moments and their nonzero constant final Euclidean remainder verified.")
root=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parents[1]))
p=root/"dirk14-fourteen-old-degree-nine-seven-measured"/"replay.py"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="4875b07f20fbcb5a63a92351040423be1df462915ccea56413a7851091c8dae6"
for line in p.with_name("SHA256SUMS").read_text().splitlines():
    digest,name=line.split(maxsplit=1)
    assert sha256(p.with_name(name).read_bytes()).hexdigest()==digest
out=StringIO()
with redirect_stdout(out):s=run_path(str(p))
assert out.getvalue()==p.with_name('expected.txt').read_text()
bb,dot,check=[s[k]for k in ("bb","dot","check")]
for E in s["BANKS"]:
    A,C=E["A"],E["C"]
    rho=lambda i,j:dot(A[i],[v**j for v in C])-C[i]**(j+1)/(j+1)
    check(rho(7,6));assert bb("-1.87e-6")<rho(7,7)<bb("-1.84e-6")
    assert rho(9,6)>bb(".0000139")
    for i in (12,13):
        check(rho(i,6));check(rho(i,7))
    print(f"Embedding {E['B']['tag']}: original row 8 sixth zero, seventh strictly nonzero; row 10 sixth live; both appended rows have both zeros.")
