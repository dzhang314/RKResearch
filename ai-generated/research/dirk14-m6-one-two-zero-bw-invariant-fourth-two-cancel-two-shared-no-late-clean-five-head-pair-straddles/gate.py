#!/usr/bin/env python3
"""Exact rational controls for pooling a signed d pair of zero ordinary weight."""
from fractions import Fraction as F
from itertools import product
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
def mat(A,x):return tuple(sum(t*u for t,u in zip(a,x)) for a in A)
def dot(a,b):return sum(u*v for u,v in zip(a,b))
def had(a,b):return tuple(u*v for u,v in zip(a,b))
def I(i,n):return tuple(F(int(k==i)) for k in range(n))
stage=products=0
for (v1,v2),h1,h2 in product(((2,3),(-2,3),(5,-3),(2,-5),(-4,-1)),(-1,0,3),(-4,2)):
    v1,v2,h1,h2=map(F,(v1,v2,h1,h2))
    beta=v1+v2
    assert v1*v2 and beta
    j,p=1,3
    clock=F(2,3)
    m=v1*(h2-h1)/v2
    n=5*v1/v2
    A=tuple(tuple(map(F,r)) for r in (
        (0,0,0,0,0),
        (clock-h1,h1,0,0,0),
        (1,0,3,0,0),
        (clock-m-2-h2,m,2,h2,0),
        (-3,n,4,5,0)))
    b=(F(1),F(0),F(2),F(0),F(3))
    d=(F(0),v1,F(0),v2,F(0))
    bu=(F(1),F(2),F(0),F(3))
    du=(F(0),F(0),beta,F(0))
    T=lambda x:(x[0],x[2],(v1*x[j]+v2*x[p])/beta,x[4])
    S=lambda y:(y[0],y[2],y[1],y[2],y[3])
    K=(F(0),v2,F(0),-v1,F(0))
    assert T(K)==(0,)*4
    assert mat(A,K)==tuple(h1*t for t in K)
    NA=tuple(zip(*(T(mat(A,S(I(i,4)))) for i in range(4))))
    assert all(NA[i][k]==0 for i in range(4) for k in range(i+1,4))
    vecs=tuple(I(i,5) for i in range(5))
    if direct:vecs+=((F(3),F(0),F(5),F(-7),F(9)),)
    for x in vecs:
        assert mat(NA,T(x))==T(mat(A,x))
        assert dot(b,x)==dot(bu,T(x))
        assert dot(d,x)==dot(du,T(x))
    c=mat(A,(1,)*5)
    assert c[j]==c[p]==clock and mat(NA,(1,)*4)==T(c)
    low=(F(3),F(2),F(7),F(2),F(-3))
    mid=(F(4),F(-3),F(2),F(-3),F(0))
    high=(F(9),F(-1),F(0),F(2),F(4))
    for u,v in ((low,high),(mid,high),(low,mid),(mid,mid),(high,low)):
        assert T(had(u,v))==had(T(u),T(v))
        products+=1
    assert T(had(high,high))!=had(T(high),T(high))
    stage+=1
print(stage,"signed d-pair causal quotient controls;",products,"truncated-product controls")
