#!/usr/bin/env python3
"""Literal shortened inverse rows: cancellation uses every raw prefix position."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]
for ell,keep in (((2,-3,1),2),((2,3,-4,-1),3),((3,0,-7,2,2),3),((3,-3),1)):
    raw=[Q(c) for c in ell]
    assert not sum(raw)
    prefix=raw[:keep]
    i=next(j for j,x in enumerate(prefix) if x)
    tap=[Q(j+1,j+3) for j in range(keep)]
    tap[i]=Q(0)
    tap[i]=-sum(a*b for a,b in zip(prefix,tap))/prefix[i]
    for scale in (Q(7,2),Q(-3,5)):
        if direct:
            weights=[v*scale for v in prefix]+[Q(-13,11)]*(len(raw)-keep)
            N=[tap+[Q(0)]*(len(raw)-keep)]
            assert sum(a*b for a,b in zip(N[0],raw))==0
            assert sum(a*b*Q(5,7) for a,b in zip(N[0],weights))==0
        else:
            contributions=[(a*b,a*b*scale*Q(5,7)) for a,b in zip(tap,prefix)]
            assert all(sum(c)==0 for c in zip(*contributions))
print("four raw inverse prefix supports preserve the exact zero tap, including split signed sources")
