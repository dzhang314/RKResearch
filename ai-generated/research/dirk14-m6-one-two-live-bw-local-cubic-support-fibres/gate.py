#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
for a,b,c in combinations(map(Q,(-3,-1,0,1,4,6)),3):
    ts=(a,b,c)
    if direct:
        v=(c-b,a-c,b-a)
        k=sum(t*t*w for t,w in zip(ts,v))
        assert k
        row=tuple(w/k for w in v)
    else:
        row=tuple(1/prod(t-u for u in ts if t!=u) for t in ts)
    assert all(row)
    assert row[0]>0 and row[1]<0 and row[2]>0
    assert tuple(sum(t**j*w for t,w in zip(ts,row)) for j in range(3))==(0,0,1)
print("Twenty exact signed three-carrier profiles, with opposite middle sign and nonzero square, verified.")
