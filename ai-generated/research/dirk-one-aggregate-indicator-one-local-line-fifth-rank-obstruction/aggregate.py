#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert argv[1:] in ([],["direct"])
for sigma,tau,a in ((Q(2),Q(7),Q(5)),(Q(2),Q(1),Q(2)),(Q(-3),Q(2),Q(-3))):
    elapsed=((sigma,Q(-4),"mask"),(tau,Q(3,2),"theta"),(sigma,Q(7,3),"mask"),
             (0,Q(9),"zero"),(a,Q(-5,3),"outside"),(tau,Q(1,7),"theta"),
             (a,Q(19,6),"outside"))
    for stop in range(1,len(elapsed)+1):
        rows=elapsed[:stop]
        sums={tag:sum(w for _,w,g in rows if g==tag) for tag in ("mask","theta","outside","zero")}
        for j in range(1,5):
            actual=sum(w*x**j for x,w,_ in rows)
            if argv[1:]==["direct"]:
                by_group=[sum(w*x**j for x,w,g in rows if g==tag) for tag in sums]
                assert actual==sum(by_group)
                assert by_group[:3]==[sums["mask"]*sigma**j,sums["theta"]*tau**j,sums["outside"]*a**j]
            else:
                assert actual==sums["mask"]*sigma**j+sums["theta"]*tau**j+sums["outside"]*a**j
print("Exact multi-row mask aggregation verified, including the colliding nonmask clock.")
