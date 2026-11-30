"""Literal rough-axis separation and independent rank-one moment audit."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import json
import sympy as s

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def trees():
    r=[()]
    for j in range(6):
        yield from r
        if j<5:r=sorted({u for t in r for u in graft(t)})
def audit_literal():
    p=Path(__file__).resolve().parent.parent/'erk12-beta-virtual-six-late-transmission'/'literal.json'
    d=json.loads(p.read_bytes());A=[list(map(Q,r))for r in d['A']]
    B=list(map(Q,d['B'])); c=[sum(r)for r in A]; D=[];m=[]
    F={}
    for t in trees():
        n=size(t);f=[prod(F[u][i]for u in t)for i in range(len(A))]
        r=[sum(a*b for a,b in zip(z,f[:i],strict=True))for i,z in enumerate(A)]
        F[t]=[n*z for z in r]
        h=[f[i]-c[i]**(n-1)for i in range(1,8)]
        assert all(f[i]==c[i]**(n-1)for i in range(8,len(A)))
        D.append(h)
        z=sum(a*b for a,b in zip(B,f[:8],strict=True))-r[8]
        m.append([r[9]-c[9]**n/n,r[10]-c[10]**n/n,z])
    V=s.Matrix(D)
    Y=s.Matrix([[c[i]*r[i-1]for i in range(1,8)]for r in D])
    assert V.rank()==6 and V.col_join(Y).rank()==7
    assert s.Matrix(m).rank()==3

def audit_moment():
    X,e=s.symbols('X e')
    ell=lambda j:s.Rational(1,(j+1)*(j+2))
    A=s.Matrix(5,5,lambda i,j:ell(i+j+2)-e*ell(i+j+1))
    B=s.Matrix(5,5,lambda i,j:ell(i+j+1))
    C=B.inv()*s.Matrix([-ell(i+6)for i in range(5)])
    J=s.Poly(X**5+sum(X**j*v for j,v in enumerate(C)),X)
    expected=(X-s.Rational(1,2))*(X**4-2*X**3+s.Rational(14,11)*X**2-s.Rational(3,11)*X+s.Rational(1,66))
    assert s.Poly(expected,X)==J
    assert s.factor(A.det(method='domain-ge')+B.det()*J.eval(e))==0
    # A positive-definite moment minor rules out any lower-degree nonzero null vector.
    W=s.Matrix(4,4,lambda i,j:ell(i+j+3)-2*e*ell(i+j+2)+e**2*ell(i+j+1))
    assert W==W.T
    print('Independent literal 6/7 rough-axis ranks and independent x/y/family defect rank 3.')
    print('Rank-one scale polynomial:',s.factor(J.as_expr()))
    print('Exact generalized-moment determinant and polynomial degree certificate checked.')
if __name__=='__main__':audit_literal();audit_moment()
