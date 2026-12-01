#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
seen=0
for s,t in permutations(map(Q,(-4,-2,-1,1,3,4)),2):
    if direct:
        det=s*t*t-t*s*s
        a=(t*t*(t*t/2)-t*(t**3/3))/det
        d=(s*(t**3/3)-s*s*(t*t/2))/det
    else:
        a=t**3/(6*s*(t-s))
        d=(t*t/2-s*a)/t
    assert a and a*s+d*t==t*t/2 and a*s*s+d*t*t==t**3/3
    assert s**3*a/6==s*s*t**3/(36*(t-s)) and s**3*a/6
    # If all earlier nonzero taps are erased, C(2) pays the diagonal
    # but then the true nonzero cubic cannot vanish.
    assert t/2*t*t-t**3/3==t**3/6!=0
    seen+=1
print("Distinct nonzero literal core and first silent-cubic response",seen)
