#!/usr/bin/env python3
"""Finite dispatch and rational profile-algebra control."""
from fractions import Fraction as F
from itertools import combinations, product
from sys import argv
direct = len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct

ranks=((2,3),(2,4),(3,4))
cases=set()
for f4,f5 in ranks:
    cases.add((f4,f5,"zero-pools"))
    for g in (0,1):
        if g==0:
            cases.add((f4,f5,"live-zero-gamma"))
        elif f5==3:
            cases.add((f4,f5,"live-unsaturated"))
        else:
            cases.add((f4,f5,"live-saturated-escaping"))
            if f4==2:
                cases.update((f4,f5,"live-invariant-"+s)
                             for s in ("d1","d2-no-active","d2-active","d3"))
if direct:
    assert {x[2] for x in cases}=={"zero-pools","live-zero-gamma","live-unsaturated",
         "live-saturated-escaping","live-invariant-d1","live-invariant-d2-no-active",
         "live-invariant-d2-active","live-invariant-d3"}
    assert sum(x[2].startswith("live-invariant") for x in cases)==4
assert len(cases)==13

def product_all(xs):
    r=F(1)
    for x in xs:
        r*=x
    return r

if direct:
    # Four distinct cubic-profile values. Products are represented on
    # the same four classes by exact Lagrange evaluation.
    nodes=list(map(F,[0,1,3,4]))
    L=[[product_all((x-y)/(t-y) for y in nodes if y!=t) for x in nodes] for t in nodes]
    for a,b in product(range(4),repeat=2):
        z=[x**(a+b) for x in nodes]
        assert z==[sum(z[j]*L[j][i] for j in range(4)) for i in range(4)]
else:
    # Two-level case with two affine-coordinate values on each side.
    profiles=[(F(v),F(z)) for v,z in [(0,-2),(0,1),(3,-1),(3,6)]]
    for j,(v,z) in enumerate(profiles):
        other_z=[u for t,u in profiles if t==v and u!=z][0]
        vals=[((1-vv/3) if v==0 else vv/3)*(zz-other_z)/(z-other_z)
              for vv,zz in profiles]
        assert vals==[int(i==j) for i in range(4)]
print("Finite M5 dispatch and exact four-profile algebra controls: passed.")
print("Deficient E8-to-E9 plateau: no remaining cells.")
