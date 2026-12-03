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
coords=a["cphys"];I=a["measure"]
old=[O-coords[i]for i in I]
def hull(L):
    H=[O]
    for t in L:
        H=[a-t*b for a,b in zip([Z]+H,H+[Z],strict=True)]
    return H
def mul(P,Q):
    ans=[Z]*(len(P)+len(Q)-1)
    for i,a in enumerate(P):
        for j,b in enumerate(Q):
            ans[i+j]=ans[i+j]+a*b
    return ans
B=hull(old)
L=lambda j:sum((a/(i+j+1)for i,a in enumerate(B)),start=Z)
Vs=[[L(j+4),-7*L(j+3),14*L(j+2),-8*L(j+1)]for j in range(5)]
def minor(i,j):
    M=[a-b for a,b in zip(mul(Vs[i],Vs[j+1]),mul(Vs[j],Vs[i+1]),strict=True)]
    return [a/bb("1e-3")for a in M]
def det(A):
    A=[L.copy()for L in A]
    D=O
    for j in range(len(A)):
        R=[i for i in range(j,len(A))if 0 not in A[i][j]]
        if not R:return None
        k=max(R,key=lambda i:abs(A[i][j]).lower())
        if k!=j:
            A[j],A[k]=A[k],A[j]
            D=-D
        m=A[j][j]
        D*=m
        for L in A[j+1:]:
            d=L[j]/m
            for k in range(j+1,len(A)):
                L[k]=L[k]-d*A[j][k]
    return D
def syl(p,q):
    return ([([Z]*i)+p+([Z]*(5-i))for i in range(6)]+
            [([Z]*i)+q+([Z]*(5-i))for i in range(6)])
P,Q=minor(0,2),minor(1,3)
assert bb("-4.482e-8")<P[-1]<bb("-4.479e-8")
assert bb("-4.178e-8")<Q[-1]<bb("-4.174e-8")
D=det(syl(P,Q))
assert D is not None and bb("-2.087e-84")<D<bb("-2.084e-84")
print("Two degree-six scalar minors have live leading coefficients and a strictly nonzero shifted Sylvester square.")
