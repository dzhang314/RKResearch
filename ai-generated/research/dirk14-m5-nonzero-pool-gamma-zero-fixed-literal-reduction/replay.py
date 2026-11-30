#!/usr/bin/env python3
"""Exact signed finite-integration examples and identities, not RK tableaux."""
from fractions import Fraction as F
from itertools import permutations,product
xs=[F(-5,3),F(-1,2),F(0),F(2,3),F(7,4)]
tests=0
for vals in permutations(xs,4):
    for mass in (F(1,56),F(3,7)):
        w=[]
        for a in vals:
            v=mass
            for b in vals:
                if b!=a:v*=(-b)/(a-b)
            w.append(v)
        for j in range(4):
            assert sum(a**j*b for a,b in zip(vals,w))==(mass if j==0 else 0)
        hull=F(1)
        for a in vals:hull*=-a
        assert sum(a**4*b for a,b in zip(vals,w))==-mass*hull
        if 0 in vals:assert w[vals.index(0)]==mass and sum(bool(q) for q in w)==1
        tests+=1
for p,r,s,V in product(xs,repeat=4):
    m2=p*V;m3=p*m2
    assert m3-(r+s)*m2+r*s*V==V*(p-r)*(p-s)
    for a,b in product(xs,repeat=2):
        assert (a+b)*(a*r+b*s)-(a*a*r+b*b*s)==a*b*(r+s)
        tests+=1
assert tests==15865
print(f"{tests} exact one-target, cubic hull and two-amplitude tests passed.")
