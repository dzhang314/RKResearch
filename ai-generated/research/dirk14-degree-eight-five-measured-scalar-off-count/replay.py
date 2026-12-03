from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-supported-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="db0eefc4d78e315e3677ee0ecb8440eb5902a2fe56d7ee04fa116ff025e92e1a"
assert sha256(p.with_name("SHA256SUMS").read_bytes()).hexdigest()=="7997a82e1a19346c794be44d6ca98ef4255880709f08acfe70a9b6ac8e7c100d"
stdout=StringIO()
with redirect_stdout(stdout):
    a=run_path(str(p))
assert stdout.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,solve=[a[k]for k in ("bb","Z","O","solve")]
coords=a["cphys"]
old=[O-coords[i]for i in a["measure"]]
assert len(old)==5 and old[0]==O
def hull(xs):
    h=[O]
    for x in xs:
        h=[a-x*b for a,b in zip([Z]+h,h+[Z],strict=True)]
    return h
B=hull(old)
L=lambda j:sum((a/(i+j+1)for i,a in enumerate(B)),start=Z)
def hankel(n):
    return [[L(i+j) for j in range(n)] for i in range(n)]
def det(H):
    n=len(H)
    return sum(((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
                *prod(H[i][p[i]] for i in range(n))
                for p in permutations(range(n))),start=Z)
A=hankel(4)
assert bb("9.144e-22")<det(A)<bb("9.145e-22")
assert bb("-5.105e-27")<det(hankel(5))<bb("-5.104e-27")
print("Fixed physical old hull: two strict signed Hankel determinants, including 5-square nonvanishing.")
U=solve(A,[-L(j+5)for j in range(4)])+[Z,O]
V=solve(A,[-L(j+4)for j in range(4)])+[O]
assert U[4]==Z and U[5]==V[4]==O
for P in U,V:
    for j in range(4):
        assert 0 in sum((L(j+k)*v for k,v in enumerate(P)),start=Z)
print("Four paid scalar moments yield the exact monic five-off pencil U+eta V.")
