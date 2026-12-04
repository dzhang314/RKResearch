#!/usr/bin/env python3
"""Exact dimension and degree allocations for the core coupling."""
from itertools import product
import sys
if sys.argv[1]=="fast":
    live=tuple((z,k,z-k) for z,k in product(range(4),range(5)) if z>=k)
    gauss=tuple(k for k in range(5) if all(k>z for z in range(4)))
    slots=tuple((j,16 if j==6 else 15) for j in range(3,7) if j>4 and j!=5)
elif sys.argv[1]=="direct":
    live=[]
    for z in range(4):
        for k in range(5):
            degrees=[h for h in range(6-k) if h+(5-z)<=5-k]
            if degrees:live.append((z,k,max(degrees)))
    live=tuple(live)
    gauss=tuple(k for k in range(5) if not any(kk==k for _,kk,_ in live))
    slots=[]
    for double in range(3,7):
        m4=3+int(double<=4)
        m5=4+int(double<=5)
        if m4==4 or m5==5: continue
        slots.append((double,20-m5))
    slots=tuple(slots)
else:
    raise AssertionError(sys.argv[1])
assert gauss==(4,)
assert slots==((6,16),)
print("Possible nonzero moving couplings (z, k, maximum polynomial degree):",live)
print("Forced-Gaussian adjoint core dimension:",gauss)
print("Core-four rank-nineteen surviving (adjoint double arrival, e8):",slots)
