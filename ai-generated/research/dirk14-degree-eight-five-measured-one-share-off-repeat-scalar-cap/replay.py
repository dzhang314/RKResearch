from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
from itertools import combinations

p=Path(__file__).resolve().parents[1]/"dirk14-degree-eight-five-measured-supported-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="db0eefc4d78e315e3677ee0ecb8440eb5902a2fe56d7ee04fa116ff025e92e1a"
b=StringIO()
with redirect_stdout(b):
    a=run_path(str(p))
assert b.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O=[a[k]for k in ("bb","Z","O")]
C=a["cphys"];I=a["measure"]
old=[O-C[i]for i in I]
def hull(L):
    H=[O]
    for t in L:
        H=[a-t*b for a,b in zip([Z]+H,H+[Z],strict=True)]
    return H
def det3(A):
    return sum((A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3])
        for i in range(3)),start=Z)
certs=[('4.91e-18','4.93e-18'),('1.11e-17','1.13e-17'),('1.06e-16','1.08e-16'),('4.82e-16','4.84e-16')]
for share,(s,(lo,hi)) in enumerate(zip(sorted(old[1:],key=lambda x:x.mid()),certs,strict=True),1):
    assert s>0
    assert all(abs(b-d).lower()>bb(".01")for b,d in combinations(old+[Z,2*s,4*s],2))
    L=hull(old+[Z,2*s,4*s])
    m=[sum((a/(k+j+1)for k,a in enumerate(L)),start=Z)for j in range(6)]
    rows=[m[j:j+3]for j in range(4)]
    ds=[det3([rows[j]for j in K])for K in combinations(range(4),3)]
    assert bb(lo)<ds[0]<bb(hi)
    assert all(0 not in d for d in ds)
    print(f"Old share {share}: actual four-row degree-13 scalar system has three independent homogeneous columns.")
