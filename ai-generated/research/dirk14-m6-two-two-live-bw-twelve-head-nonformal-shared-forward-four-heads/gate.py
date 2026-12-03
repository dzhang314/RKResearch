#!/usr/bin/env python3
"""Exact controls for the literal h-pivot primitive and its undropped diagonal."""
from fractions import Fraction as F
import sys

assert sys.argv[1:] in (["fast"],["direct"])
fast = sys.argv[1:] == ["fast"]
if fast:
    from flint import fmpq, fmpq_mat

def mat(a):
    return fmpq_mat([[fmpq(x.numerator,x.denominator) for x in row] for row in a])
def col(x):
    return mat([[y] for y in x])
def vals(c):
    return tuple(F(str(c[i,0])) for i in range(c.nrows()))

def rows(s,t):
    c = [F(0), s, t, F(0), 2*t-s, s, -t, s, 2*s-t, s, F(1)]
    n=len(c)
    A=[[F(0)]*n for _ in c]
    A[1][0]=A[1][1]=s/2
    h0=s**3/6
    h=[h0*(x==s) for x in c]
    assert 0 not in [s,t,s-t] and c.count(s)==4
    # Triangular scalar moment solve in two literal earlier nonzero columns.
    for i in range(2,n):
        for j in range(3,i+1):
            A[i][j] = F((i+2)*(j+3)*(1 if (i+j)%2 else -1),17+i+j)
        l=c[i]**2/2 - sum(A[i][j]*c[j] for j in range(3,i+1))
        m=c[i]**3/3+h[i] - sum(A[i][j]*c[j]**2 for j in range(3,i+1))
        A[i][1]=(t*l-m)/(s*(t-s))
        A[i][2]=(m-s*l)/(t*(t-s))
        A[i][0]=c[i]-sum(A[i])
    assert all(sum(row)==c[i] for i,row in enumerate(A))
    assert all(sum(w*x for w,x in zip(row,c))==c[i]**2/2 for i,row in enumerate(A))
    assert all(sum(w*x*x for w,x in zip(row,c))==c[i]**3/3+h[i] for i,row in enumerate(A))
    return c,A,h

for s,t in [(F(2,5),F(7,3)),(F(-3,7),F(5,11)),(F(8,5),F(-4,9)),(F(-7,2),F(-8,3))]:
    c,A,h=rows(s,t)
    n=len(c); ids=[i for i in range(n) if i != 1]
    x=[z/s for z in c]; X=[x[i] for i in ids]
    beta=[int(c[i]!=s) for i in ids]
    if fast:
        AA=mat(A)
        PP=mat([[F(i==j)-int(c[i]==s and j==1) for j in range(n)] for i in ids])
        EE=mat([[F(i==j) for j in ids] for i in range(n)])
        ss=fmpq(s.numerator,s.denominator)
        TT=PP*AA*EE/ss
        Hz=col(h)
        R=vals(PP*(AA*Hz-ss*Hz/2)/(ss*fmpq(h[1].numerator,h[1].denominator)))
        assert vals(PP*col([F(1)]*n))==tuple(beta)
        assert all(TT[j,j]==AA[i,i]/ss for j,i in enumerate(ids))
        assert all(TT[i,j]==0 for i in range(n-1) for j in range(i+1,n-1))
        def restrict(p):return vals(PP*col(p))
        def drive(p):return vals(TT*col(p))
        def source(p):return vals(AA*col(p)/ss)
    else:
        v=[sum(a*z for a,z in zip(row,h))-s*h[i]/2 for i,row in enumerate(A)]
        assert v[1]==0
        R=tuple(v[i]/(s*h[1]) for i in ids)
        def restrict(p):
            return tuple(p[i]-(p[1] if c[i]==s else 0) for i in ids)
        def drive(p):
            insert=dict(zip(ids,p))
            return tuple(sum(
                 (A[i][j]-(A[1][j] if c[i]==s else 0))*insert[j]/s
                 for j in ids)
                 for i in ids)
        def source(p):
            return tuple(sum(a*y for a,y in zip(row,p))/s for row in A)
        assert restrict([1]*n)==tuple(beta)
        for j,i in enumerate(ids):
            basis=[int(k==j) for k in range(n-1)]
            z=drive(basis)
            assert z[j]==A[i][i]/s and not any(z[:j])
    assert all(R[j] for j,i in enumerate(ids) if c[i]==s)
    for k in range(7):
        inp=[v**k for v in x]
        inp_beta=[b*v**k for b,v in zip(beta,X)]
        prim=[v**(k+1)/(k+1) for v in x]
        ip_beta=[b*v**(k+1)/(k+1) for b,v in zip(beta,X)]
        V=restrict([z-y for z,y in zip(source(inp),prim)])
        assert tuple(a-b for a,b in zip(drive(inp_beta),ip_beta))==tuple(z-r for z,r in zip(V,R))
        if k in (1,2):
            assert not any(V)
print("Four exact physical interleaving controls: causal original diagonals, both mates, and all seven polynomial compensation identities.")
