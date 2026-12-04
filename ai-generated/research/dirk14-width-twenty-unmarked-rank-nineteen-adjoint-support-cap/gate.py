#!/usr/bin/env python3
"""Exact support- and core-dimension allocations."""
from itertools import product
import sys
mode=sys.argv[1]
if mode=="fast":
    cases=tuple((f,r,n,u) for f,r,n,u in product((4,5),(1,2),range(20),range(5))
                if 7<=n+r-7<=7+int(f==4) and u>=18-n-r)
    cap=tuple((k,5-k,1-k) for k in range(1,5))
elif mode=="direct":
    cases=[]
    for f in (4,5):
        for r in (1,2):
            for rk in range(7,8+int(f==4)):
                n=rk+7-r
                for u in range(18-n-r,5): cases.append((f,r,n,u))
    cases=tuple(cases)
    cap=tuple((k,(6-k)-1,(6-k)-1-4) for k in range(1,5))
else:
    raise AssertionError(mode)
assert cases==((4,1,13,4),(4,1,14,3),(4,1,14,4),
               (4,2,12,4),(4,2,13,3),(4,2,13,4),
               (5,1,13,4),(5,2,12,4))
assert cap==((1,4,0),(2,3,-1),(3,2,-2),(4,1,-3))
assert [n for n in range(12,21) if n-5<=7]==[12]
print("Before pure-trace exclusions, (f5, pole constraints, off-pole rows, pure kernel):",cases)
print("Earlier head degree caps after four genuine clock shifts:",cap)
print("Six-label boundary: exactly twelve off-pole rows, four-dimensional invariant pure kernel, one non-scalar trace.")
