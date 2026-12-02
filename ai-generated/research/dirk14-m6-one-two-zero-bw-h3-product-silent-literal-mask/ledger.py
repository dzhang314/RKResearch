#!/usr/bin/env python3
"""Exact two-row formulas, including coincident effective sites."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
counts=[0,0,0,0]
for t,x,y in product((-3,-2,-1,1,2,3),repeat=3):
    if t==x:
        continue
    if direct:
        det=t*x*x-t*t*x
        tx=(Q(x*x,2)*x*x-Q(x**3,3)*x)/det
        dx=(t*Q(x**3,3)-t*t*Q(x*x,2))/det
    else:
        tx=Q(x**3,6*t*(x-t))
        dx=Q(x,2)-Q(x*x,6*(x-t))
    assert tx==Q(x**3,6*t*(x-t)) and tx*t+dx*x==Q(x*x,2)
    assert tx*t*t+dx*x*x==Q(x**3,3)
    z=(tx*t**3+dx*x**3-Q(x**4,4))/tx
    assert z==Q(t*(x-t)*(x-2*t),2)
    if direct:
        coeff=(0,x*y,-x-y,1)
        lhs=sum(v*t**k for k,v in enumerate(coeff))-z
        I=sum(Q(v*y**(k+1),k+1) for k,v in enumerate(coeff))
    else:
        lhs=t*(t-x)*(t-y)-z
        I=Q(y**3*(2*x-y),12)
    assert lhs==t*(t-x)*(Q(x,2)-y) and I==Q(y**3*(2*x-y),12)
    if not lhs:
        assert 2*y==x and I
        counts[1]+=1
    else:
        ratio=I/lhs/tx
        assert x**3*(2*y-x)*ratio==y**3*(2*x-y)
        counts[2]+=y==x; counts[3]+=y==t
    counts[0]+=1
print("two-stage exact samples, half-clock obstructions, x repeats, mask repeats",*counts)
