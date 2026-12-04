#!/usr/bin/env python3
"""Exact charged-cut and final refunded primitive identity checks."""
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
cases=[(3,5,0,3),(4,6,1,4),(5,6,1,4)]
if mode=="fast":
    gaps=[min(m+max(0,d+1-k)-t-max(0,m-3-k) for k in range(8))
          for _,m,d,t in cases]
    for x in map(Q,range(-4,5)):
        P=(x-1)/18; R=Q(-1,18)
        P2=(18*x-2)*P/14; R1=((18*x-2)*R-(x-1))/14
        assert R*P2-R1*P==(x-1)**2/252
elif mode=="direct":
    import sympy as s
    x=s.symbols("x")
    gaps=[]
    for _,m,d,t in cases:
        rank=[]
        for k in range(8):
            # A multiplier has at most its dimension many independent node conditions.
            u=sum(1 for j in range(d+1) if j>=k)
            o=sum(1 for j in range(m-3) if j>=k)
            rank.append(m+u-t-o)
        gaps.append(min(rank))
    P1=(x-1)/18; R0=s.Rational(-1,18)
    P2=(18*x-2)*P1/14
    R1=((18*x-2)*R0-(x-1))/14
    assert s.factor(R0*P2-R1*P1)==(x-1)**2/252
else:
    raise AssertionError(mode)
assert gaps==[1,1,1]
print("Weighted charged cuts at proper ordinal 3, 4, and 5 retain minimum kernel dimensions:",gaps)
print("Refunded final determinant: (x-1)^2/252.")
