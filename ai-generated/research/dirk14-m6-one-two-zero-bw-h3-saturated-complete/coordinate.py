#!/usr/bin/env python3
"""Check the literal two-ghost kernel witness with two exact constructions."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ('fast','direct')
count=0
for a,b in permutations((-3,-2,-1,1,2,3),2):
    nodes=(0,a,b)
    for w in (-4,-3,-2,-1,1,2,3,4):
        if w in nodes: continue
        d=tuple(prod(Q(w-t,x-t) for t in nodes if t!=x) for x in nodes)
        ell=tuple(Q(1,prod(x-t for t in nodes if t!=x)) for x in nodes)
        if argv[1]=='direct':
            X=(0,Q(1),-d[1]/d[2])
        else:
            X=(0,d[2],-d[1])
        assert sum(x*z for x,z in zip(X,d))==0
        assert sum(x*z for x,z in zip(X,ell))
        assert all(sum(x*z*Q(3,5)**k for x,z in zip(X,d))==0 for k in range(3))
        count+=1
print("literal same-clock ordinary-silent complement checks",count)
