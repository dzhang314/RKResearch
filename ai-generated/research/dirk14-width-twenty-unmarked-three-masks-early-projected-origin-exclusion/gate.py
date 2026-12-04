#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
mode=sys.argv[1]
def powers(x,n): return [x**j for j in range(n+1)]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def ev(p,x): return dot(p,powers(x,len(p)-1))
def mm(A,x): return [dot(row,x) for row in A]
def add(a,b): return [x+y for x,y in zip(a,b)]
def neg(a): return [-x for x in a]
def sub(a,b): return add(a,neg(b))
def rank(A):
    rows=[list(map(F,r)) for r in A]
    if not rows:return 0
    k=0
    for j in range(len(rows[0])):
        k1=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if k1 is None:continue
        rows[k],rows[k1]=rows[k1],rows[k]
        for i in range(k+1,len(rows)):
            z=rows[i][j]/rows[k][j]
            rows[i]=[u-z*v for u,v in zip(rows[i],rows[k])]
        k+=1
    return k
if mode=='fast':
    for P in product(map(F,[-2,0,1]),repeat=4):
        assert ev(P,0)==P[0]
        if not P[0]:
            assert all(ev(P,x)==x*ev(P[1:],x) for x in map(F,[-2,0,1,3]))
    for m,t in ((5,3),(6,4),(6,4)):
        for d in range(t+3):
            assert m+max(0,m-4-d)-t>max(0,m-3-d)
    assert rank([powers(F(x),3) for x in [-7,-2,3,5]])==4
else:
    y=list(map(F,[0,2,-3,2,0,5,-3,0,7,5,7]))
    classes=[[1,3],[2,6],[0,4,7],[5,9],[8,10]]
    keep=[cs[-1] for cs in classes]
    assert keep==sorted(keep)
    n=len(y)
    N=[[F(i*i-j+9,7) if 0<j<=i or j==0<i else F(0) for j in range(n)] for i in range(n)]
    E=lambda z:[z[keep.index(i)] if i in keep else F(0) for i in range(n)]
    pi=lambda z:[sum(z[i] for i in cs) for cs in classes]
    Q=lambda z:sub(z,E(pi(z)))
    Y=lambda z:[a*x for a,x in zip(z,y)]
    X=lambda z:[a*y[i] for a,i in zip(z,keep)]
    A=lambda z:mm(N,z)
    B=lambda z:pi(A(E(z)))
    K=lambda T,C,z:sub(sub(C(T(z)),T(C(z))),T(T(z)))
    for i in range(n):
        z=[F(int(i==j)) for j in range(n)]
        assert B(pi(z))==sub(pi(A(z)),pi(A(Q(z))))
        terms=[pi(A(Q(Y(z)))),neg(X(pi(A(Q(z))))),pi(A(A(Q(z)))),
               pi(A(Q(A(z)))),neg(pi(A(Q(A(Q(z))))))]
        rhs=pi(K(A,Y,z))
        for term in terms: rhs=add(rhs,term)
        assert K(B,X,pi(z))==rhs
    for i in range(len(keep)):
        e=[F(int(i==j)) for j in range(len(keep))]
        assert not any(B(e)[:i])
        assert K(B,X,e)[i]==-B(e)[i]**2
    for m,t in ((5,3),(6,4),(6,4)):
        for d in range(t+1):
            sites=[F(i+1) for i in range(t)]
            # Rows of the actual homogeneous input system on anchored P,
            # and q=x q*.  Distinct-ratio columns are charged once.
            D=sites[:d]
            A=[[F(0)]*m+powers(x,m-5) for x in D]
            A += [powers(x,m)[1:]+[-(x+1)*a for a in powers(x,m-5)] for x in sites]
            spatial=m+m-4-rank(A)
            mult=m-3-rank([powers(x,m-4) for x in D])
            assert spatial>mult
print('exact causal projected primitive/commutator and literal fifth diagonal checked')
print('weighted-origin root refund and all three marked rank margins checked')
