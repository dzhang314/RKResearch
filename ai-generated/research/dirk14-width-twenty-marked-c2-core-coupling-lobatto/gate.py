#!/usr/bin/env python3
"""Exact rank windows and moving-head degree bounds."""
from itertools import product
import sys
mode=sys.argv[1]
if mode=="fast":
    live=tuple((z,k,1+z-k) for z,k in product(range(3),range(5)) if 1+z>=k)
    edge=tuple((a,b,c) for a,b,c in product(range(16,20),range(17,20),range(18,20)) if a<b<c)
elif mode=="direct":
    live=[]
    for z in range(3):
        for k in range(5):
            d=[i for i in range(6-k) if i+4-z<=5-k]
            if d:live.append((z,k,max(d)))
    live=tuple(live)
    edge=tuple(sorted((20-m5,20-m4,20-m3) for m5 in range(1,5)
                      for m4 in range(1,m5) for m3 in range(1,m4)))
else:
    raise AssertionError(mode)
assert all(k<4 for _,k,_ in live)
assert edge==((16,17,18),(16,17,19),(16,18,19),(17,18,19))
print("Allowed nonzero moving degrees (z, k, degree cap):",live)
print("At k=4, surviving actual higher ranks (e8, e9, e10):",edge)
