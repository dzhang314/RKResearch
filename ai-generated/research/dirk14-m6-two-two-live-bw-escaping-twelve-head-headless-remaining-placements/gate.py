#!/usr/bin/env python3
"""Actual shared-clock barycentric controls with a retained literal origin weight."""
from fractions import Fraction as F
from itertools import product
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
def sumprod(x,y): return sum(a*b for a,b in zip(x,y))
def solve(A,b):
    a=[list(map(F,r))+[F(t)] for r,t in zip(A,b)]
    for j in range(len(b)):
        k=next(k for k in range(j,len(b)) if a[k][j])
        a[j],a[k]=a[k],a[j]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for k in range(len(b)):
            if k!=j:
                q=a[k][j]
                a[k]=[x-q*y for x,y in zip(a[k],a[j])]
    return [r[-1] for r in a]
n=0
for v,theta,s in product([(0,-2,1,3),(0,5,-4,7),(0,-1,-3,-8)],
                           [F(0),F(1,3),F(-1,2),F(4,3)], [F(-1,7),F(5,9)]):
    v=list(map(F,v))
    if direct:
        d=solve([[x**j for x in v] for j in range(4)],[0,0,0,s])
    else:
        d=[]
        for i,x in enumerate(v):
            p=F(1)
            for j,y in enumerate(v):
                if i!=j: p*=x-y
            d.append(s/p)
    assert all(w!=0 for w in d)
    assert all(sumprod(d,[x**j for x in v])==(s if j==3 else 0) for j in range(4))
    e=[u*x for u,x in zip(d,v)]
    assert sum(e)==sumprod(e,v)==0 and sumprod(e,[x*x for x in v])==s
    y=1-theta
    k=6/y**3
    beta=F(1,56) if theta==0 else F(0)
    b=[k*x+(beta if i==0 else 0) for i,x in enumerate(d)]
    assert sum(b)==beta and b[-1]*y**3/6==d[-1]
    assert [x*z for x,z in zip(b,v)]==[k*x for x in e]
    if theta==0:
        assert b[0]==6*d[0]+F(1,56)
        assert b[1:]==[6*x for x in d[1:]]
    else:
        assert b==[6*x/(1-theta)**3 for x in d]
    n+=1
assert n==24
print(f"{n} actual signed shared-clock pivot controls; inverse clock 1 retains the distinct literal origin weight.")
