#!/usr/bin/env python3
"""Independent rational denominator and live-pole rank allocations."""
from itertools import product
import sys
mode=sys.argv[1]
if mode=="fast":
    rational=tuple((f,r,n) for f,r,n in product((4,5),(6,7),range(15,21))
                   if n-7<=r+1+int(f==4))
    pole=tuple((f,n,u) for f,n,u in product((4,5),range(13,21),range(5))
               if n-6<=7+int(f==4) and u>=17-n)
elif mode=="direct":
    rational=[]; pole=[]
    for f in (4,5):
        for r in (6,7):
            for nonterminal_rank in range(8,r+2+int(f==4)):
                rational.append((f,r,nonterminal_rank+7))
        for offrank in range(7,8+int(f==4)):
            off=offrank+6
            for u in range(17-off,5):
                pole.append((f,off,u))
    rational,pole=tuple(rational),tuple(pole)
else:
    raise AssertionError(mode)
assert rational==((4,6,15),(4,7,15),(4,7,16),(5,7,15))
assert pole==((4,13,4),(4,14,3),(4,14,4),(5,13,4))
print("No-live-pole allocations (f5, E5 trace rank, active rows):",rational)
print("Live-pole allocations (f5, off-pole live rows, invariant pure kernel):",pole)
