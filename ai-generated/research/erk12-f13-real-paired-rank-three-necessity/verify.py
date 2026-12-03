"""Independent exact arithmetic for the Jacobi, signed tests and all affine roots."""
from fractions import Fraction as Q
from itertools import permutations,combinations
import sympy as S
X=S.symbols("X")
J4=X**4-2*X**3+S.Rational(4,3)*X**2-X/3+S.Rational(1,42)
J5=X**5-S.Rational(5,2)*X**4+S.Rational(25,11)*X**3-S.Rational(10,11)*X**2+S.Rational(5,33)*X-S.Rational(1,132)
def i(f):
    return sum(v/(k[0]+1)for k,v in S.Poly(S.expand(f),X).terms())
w=X*(1-X)
assert all(i(w*J4*X**j)==0 for j in range(4))
assert all(i(w*J5*X**j)==0 for j in range(5))
assert i(w*J4**2)>0 and i(w*J5**2)>0 and S.gcd(J4,J5)==1
assert len(S.Poly(J5,X).intervals(inf=0,sup=1))==5

def rank(v):
    return S.Matrix(v).rank()

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def den(c,j):
    from math import prod
    return prod((c[j]-x for i,x in enumerate(c)if i!=j),start=Q(1))

for n in (5,6):
    for arr in ([-3,-1,1,2,4,9],[0,1,3,-4,9,6]):
        c=list(map(Q,arr[:n]))
        nn=[den(c,j)for j in range(n)]
        B=[[v**k/d for v,d in zip(c,nn,strict=True)]for k in range(n-1)]
        for r in range(n-1):
            assert rank(B[:n-1-r])==n-1-r
            assert all(dot(p,[v**l for v in c])==0 for p in B[:n-1-r] for l in range(r+1))
        for l in [[Q(1)]*n]+[[v-r for v in c]for r in c+[Q(77)]]:
            for k in range(2):
                M=S.Matrix([[l[j]*B[i][j]for j in range(n)]for i in range(n-1-k)])
                assert M.rank()==n-1-k
                for p in M.nullspace():
                    assert all(v==0 for v in M*p)
print("exact monic Jacobi orthogonality and no shared root; all 5 roots isolated in (0,1)")
print("independent signed/exterior barycentric and singleton-zero affine required-space cases")
