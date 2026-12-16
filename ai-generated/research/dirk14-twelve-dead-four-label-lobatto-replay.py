#!/usr/bin/env python3
# Finite-field certificate for the four-dead-label Lobatto bootstrap.
from itertools import combinations
from math import comb, prod

p=1237
D=[1,-27,225,-825,1485,-1287,429]
roots=[184,435,507,731,803,1054]
assert all(p%d for d in range(2,36))
assert all(j%p for j in range(1,8)) and D[-1]%p
assert [sum(c*comb(i,j)*(-1)**j for i,c in enumerate(D) if i>=j)
        for j in range(len(D))]==D  # D(1-y)=D(y)
def ev(poly,x):
    y=0
    for c in poly[::-1]: y=(x*y+c)%p
    return y
assert len(set(roots+[1]))==7 and all(roots) and all(ev(D,r)==0 for r in roots)
assert ev(D,0)==ev(D,1)==1
def conv(f,g):
    c=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,w in enumerate(g):
            c[i+j]=(c[i+j]+v*w)%p
    return c
X=roots+[1]
expect=[1192,787,994,395]
for k,e in zip(range(2,6),expect):
    vals=[]
    for u in X:
        for prior in combinations([v for v in X if v!=u], k-1):
            f=[0,1]
            for v in prior+(u,):
                f=conv(f,[-v,1])
            vals.append(ev([0]+[v*pow(i+1,-1,p)%p for i,v in enumerate(f)],u))
    assert len(vals)==7*comb(6,k-1) and all(vals)
    assert prod(vals)%p==e
    print("tuple size",k,"nonzero residues",len(vals),"product",e)
