#!/usr/bin/env python3
"""Exact rational controls for the compensated terminal-coordinate quotient."""
from fractions import Fraction as F
from itertools import product
from sys import argv

assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])
def mat(A,x):return tuple(sum(v*w for v,w in zip(a,x)) for a in A)
def cm(x,y):return tuple(v*w for v,w in zip(x,y))
def dp(x,y):return sum(v*w for v,w in zip(x,y))
def I(i,n):return tuple(F(int(i==j)) for j in range(n))

cnt=cnt_prod=0
for eta,delta in product(map(F,(-2,3,7)),map(F,(0,2,-1,5))):
    # This is algebra/interface control, not an order-14 tableau.
    p,j,s=1,3,4
    A=tuple(tuple(map(F,r)) for r in (
       (0,0,0,0,0), (2,-1,0,0,0), (-3,4,5,0,0),
       (0,1-delta,0,delta,0), (0,1+eta*delta,0,-eta*delta,0)))
    b=tuple(map(F,(2,-eta,4,eta,1)))
    bp=tuple(map(F,(2,0,4,1)))
    T=lambda x:(x[0],x[p],x[2],x[s]+eta*(x[j]-x[p]))
    S=lambda y:(y[0],y[p],y[2],y[p],y[-1])
    K=tuple(x-eta*y for x,y in zip(I(j,5),I(s,5)))
    assert T(K)==(0,)*4 and mat(A,K)==tuple(delta*v for v in K)
    assert mat(A,I(s,5))==(0,)*5
    kept=tuple(T(mat(A,S(I(k,4)))) for k in range(4))
    Ap=tuple(zip(*kept))
    assert all(Ap[i][k]==0 for i in range(4) for k in range(i+1,4))
    for k in range(5):
        x=I(k,5)
        assert T(mat(A,x))==mat(Ap,T(x))
        assert dp(b,x)==dp(bp,T(x))
    x=(F(3),F(-2),F(7),F(5),F(1))
    if direct:
        # Check the full linear coordinate system again on an inhomogeneous vector.
        assert mat(Ap,T(x))==T(mat(A,x))
        assert S(T(x))==tuple(y-(x[j]-x[p])*z for y,z in zip(x,K))
    low=(F(3),F(-2),F(7),F(-2),F(-2))
    mid=(F(2),F(5),F(-3),F(5),F(1))
    high=(F(4),F(6),F(-2),F(-1),F(3))
    for u,v in ((low,low),(low,mid),(mid,mid),(low,high),(high,low)):
        assert T(cm(u,v))==cm(T(u),T(v))
        cnt_prod+=1
    assert T(cm(mid,high))!=cm(T(mid),T(high))
    assert T((F(1),)*5)==(1,)*4
    assert mat(Ap,(1,)*4)==T(mat(A,(1,)*5))
    cnt+=1
print(cnt,"rational compensated quotient controls;",cnt_prod,"truncated-product controls")
