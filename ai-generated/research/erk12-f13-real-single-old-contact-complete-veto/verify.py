"""Independent rational rank and all-degree strict duplicate fold controls."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import sympy as S
for n in (3,4,5):
    z=list(map(Q,[-3,5,2,-1,4][:n]))
    N=[prod((c-d for j,d in enumerate(z)if i!=j),start=Q(1))for i,c in enumerate(z)]
    M=[[c**k/d for c,d in zip(z,N,strict=True)]for k in range(n)]
    assert all(sum(v)==0 for v in M[:-1]) and sum(M[-1])==1
    assert S.Matrix(M).rank()==n
    for l in ([Q(1)]*n, *[[c-r for c in z]for r in z+[Q(0),Q(1)]]):
        for k in (1,2):
            a=S.Matrix([[u*v for u,v in zip(r,l,strict=True)]for r in M[:n-k]])
            assert a.rank()==n-k
    for sc in [Q(-11),Q(0),Q(19)]:
        y=Q(7,5)
        B=S.Matrix([r+[sc*y**i]for i,r in enumerate(M)])
        C=S.Matrix([r+[sc*y**i]for i,r in enumerate(M[:-1])])
        assert B.rank()==n and C.rank()==n-1
        k=S.Matrix([Q(1)]*n+[Q(0)])
        assert C*k==S.zeros(n-1,1) and B*k!=S.zeros(n,1)
print("exact affine-mask and contact-weighted paired spaces for signed/exterior controls")

A=[[],[Q(6,7)],[Q(4,3),Q(-2,3)],[Q(4,3),Q(-2,3),Q(0)],[Q(0),Q(3,2),Q(-7,6),Q(11,8)]]
b=list(map(Q,[-1,-2,3,-4,5]))
ret=[0,1,2,4];gone=3;old=2
Ap=[]
for i in ret:
    r=A[i].copy()
    if gone<i:
        r[old]+=r[gone]
        r.pop(gone)
    Ap.append(r)
bp=[b[i]+(b[gone]if i==old else 0)for i in ret]
def reads(A):
    @lru_cache(None)
    def v(t):
        return [prod((sum(a*b for a,b in zip(r,v(u)))for u in t),start=Q(1))for r in A]
    return v
L=[{()}]
def add(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for v in add(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
for j in range(1,7):L.append({v for t in L[-1]for v in add(t)})
F,G=reads(A),reads(Ap)
for U in L:
    for t in U:
        assert F(t)[gone]==F(t)[old]
        assert [F(t)[i]for i in ret]==G(t)
        assert sum(a*v for a,v in zip(b,F(t),strict=True))==sum(a*v for a,v in zip(bp,G(t),strict=True))
print("literal signed outgoing-tap/output pooling, independent 85-tree strict fold control")
