#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
xs=tuple(map(Q,(-2,-1,1,3)))
d=tuple(Q(1)/prod(x-y for y in xs if y!=x) for x in xs)
assert all(sum(s*x**j for s,x in zip(d,xs))==0 for j in range(3))
cases=0
for a,b,c,z in product((-2,0,1), repeat=4):
    w=[a+b*x for x in xs]
    u=[c+z*x for x in xs]
    v=[s+t for s,t in zip(w,u)]
    if direct:
        quad=[3*s*s+3*s*t+t*t for s,t in zip(w,u)]
    else:
        quad=[r*r+r*s+s*s for r,s in zip(v,w)]
    assert all(r**3-s**3==t*k for r,s,t,k in zip(v,w,u,quad))
    assert sum(s*k for s,k in zip(d,quad))==0
    cases+=1
assert 4+4+4+1==13 and 5+5==10
print("Cube difference as an actual width-two product on one local axis",cases)
