#!/usr/bin/env python3
"""Exact finite controls for a paid covector move followed by causal substitution."""
from fractions import Fraction as F
from itertools import product
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def mat(A,x):return tuple(dot(r,x) for r in A)
def conj(A,order):return tuple(tuple(A[i][j] for j in order) for i in order)
def I(n,i):return tuple(F(int(i==j)) for j in range(n))
def lower(A):return all(A[i][j]==0 for i in range(len(A)) for j in range(i+1,len(A)))
def control(r,alpha,skip):
    m,j,p=1,3,4+skip
    n=p+2
    # Low theta trace is span(1,g), with g_m=1, g_j=r and g_p=0.
    ell=tuple(F({m:-r,j:1,p:r-1}.get(i,0)) for i in range(n))
    assert ell[p]
    A=[[F(i+2*k+1) if k<=i else F(0) for k in range(n)] for i in range(n)]
    A[p]=[(alpha*ell[k]-ell[m]*A[m][k]-ell[j]*A[j][k])/ell[p] for k in range(n)]
    assert lower(A)
    assert tuple(dot(ell,r) for r in zip(*A))==tuple(alpha*v for v in ell)
    order=tuple(range(j+1))+(p,)+tuple(range(j+1,p))+tuple(range(p+1,n))
    assert all(not A[p][i] and not A[i][p] for i in range(j+1,p))
    B=conj(A,order)
    b=tuple(F(0) if i in (m,j) else F(i+1) for i in range(n))
    bp=tuple(b[i] for i in order)
    assert lower(B)
    x=tuple(F((i-2)**2-5) for i in range(n))
    perm=lambda v:tuple(v[i] for i in order)
    assert mat(B,perm(x))==perm(mat(A,x)) and dot(bp,perm(x))==dot(b,x)
    retained=tuple(i for i in range(n) if i!=j)
    assert order[j+1]==p and order[m]==m
    T=lambda x:tuple(x[i] for i in retained)
    def S(y):
        # After dropping j, p has retained index j (originally j+1 inside B).
        v=(1-r)*y[retained.index(j+1)]+r*y[retained.index(m)]
        return y[:j]+(v,)+y[j:]
    E=tuple(zip(*(T(mat(B,S(I(n-1,k)))) for k in range(n-1))))
    assert lower(E)
    g=tuple(F({m:1,j:r,p:0}.get(i,0)) for i in range(n))
    for U in ((F(1),)*n,g,x):
        U=perm(U)
        assert T(S(T(U)))==T(U)
        z=mat(B,S(T(U)))
        assert T(z)==mat(E,T(U))
    G=perm(g)
    assert S(T(G))==G
    if direct:
        assert S(T((F(1),)*n))==(F(1),)*n
        assert tuple(dot(perm(ell),c) for c in zip(*B))==tuple(alpha*t for t in perm(ell))
    return skip
counts=[control(F(r),F(alpha),k) for r,alpha,k in product((-2,2,3),(0,1,4),(0,1,3))]
assert len(counts)==27 and sum(counts)==36
print("27 exact signed permutation/decoder controls, including both directions of all 36 crossed row pairs")
