#!/usr/bin/env python3
"""Independent integer allocations used by the adjoint/clean-rank proof."""
from itertools import product
import sys
mode=sys.argv[1]
if mode=="fast":
    choices=tuple((n,k,n-7,6-k) for n,k in product(range(21),range(7))
                  if 15<=n<=16 and 19-n<=k<=min(4,20-n))
    branch=tuple((head,r,n) for head,r,n in product(("cyclic","local"),(6,7),(15,16))
                 if n-7<=r+2)
elif mode=="direct":
    choices=[]
    for nclean in (5,4):
        for live in (1,0):
            k=nclean-live
            if k<=4: choices.append((20-nclean,k,13-nclean,6-k))
    choices=tuple(sorted(choices))
    branch=[]
    for h in ("cyclic","local"):
        for r in range(6,8):
            for clean in range(5,3,-1):
                if (13-clean)-(r+1)<=1: branch.append((h,r,20-clean))
    branch=tuple(branch)
else:
    raise AssertionError(mode)
assert choices==((15,4,8,2),(16,3,9,3),(16,4,9,2))
assert branch==(("cyclic",6,15),("cyclic",7,15),("cyclic",7,16),("local",6,15),("local",7,15),("local",7,16))
print("Actual (active rows, clean pure rank, E6 trace, F6 trace):",choices)
print("An at-most-one extra direction after E5 and its clock enlargement leaves:",branch)
print("Fifth pure rank five allows only 15 active rows and the grade-five single-head obstruction.")
