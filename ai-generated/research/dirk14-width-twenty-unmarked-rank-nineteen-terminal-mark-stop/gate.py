#!/usr/bin/env python3
"""Exact terminal-zero rank, clean lift, and live count checks."""
from itertools import product
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
if mode=="fast":
    banks=tuple((j,19-(12-j)) for j in range(7,12))
    shapes=tuple((f,n,n-6,18-n) for f,n in product((4,5),range(14,20))
                 if n-6<=7+int(f==4))
    lift=tuple((c,b,g) for c,b,g in product((Q(0),Q(1,3),Q(1)),map(Q,range(-1,2)),map(Q,range(-1,2)))
               if (1-c)*g==0 and (b!=0 or g==0))
elif mode=="direct":
    banks=tuple((13-j,20-1-(j-1)) for j in range(6,1,-1))
    shapes=tuple((f,n,n-6,18-n) for f in range(4,6) for extra in range(7,9)
                 for n in [extra+6] if 18-n<=4 and (f==4 or extra<=7))
    l=[]
    for c in (Q(0),Q(1,3),Q(1)):
        for b in map(Q,range(-1,2)):
            for g in map(Q,range(-1,2)):
                # Witness normalized to b_s=f_s=1. Solve the two literal equations.
                if b:
                    fv=-g/b
                    if c*b*fv+g==0:l.append((c,b,g))
                elif g==0:l.append((c,b,g))
    lift=tuple(l)
else:
    raise AssertionError(mode)
assert banks==((7,14),(8,15),(9,16),(10,17),(11,18))
assert shapes==((4,14,8,4),)
assert all(g==0 or (c==1 and b) for c,b,g in lift)
assert any(g for _,_,g in lift)
print("Projected genuine grade-seven through eleven ranks:",banks)
print("Only live-count allocation before the pure trace stop:",shapes)
print("Two exact clean-lift equations: nonzero endpoint displacement requires a weighted clock-one row.")
