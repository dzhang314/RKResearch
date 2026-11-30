#!/usr/bin/env python3
"""Independent rational polynomial replay of the two scalar gates."""
from fractions import Fraction as F
from itertools import product

def multiply(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def hull(nodes):
    p=[F(1)]
    for r in nodes:p=multiply(p,[-r,F(1)])
    return p
def j_at(p,r):
    return sum((a*r**(i+1)/(i+1) for i,a in enumerate(p)),F(0))
vals=[F(-3,5),F(-1,2),F(1,7),F(2,3),F(5,6),F(1)]
n=0
for t,A,z in product(vals,repeat=3):
    assert j_at(hull([F(0),z,t]),t)==t**3*(2*z-t)/12
    assert j_at(hull([F(0),t,A,z]),t)==t**3*(-3*t*t+5*t*(A+z)-10*A*z)/60
    h=t/2
    assert j_at(hull([F(0),t,A,h]),t)==-t**5/120!=0
    n+=1
assert n==216
for u,y in product(vals,repeat=2):
    if u==y:continue
    for k in range(3):
        p=lambda t:t**k
        e=(1-u/y)*p(F(0))+(u/y)*p(y)-p(u)
        assert e==(F(0) if k<2 else u*(y-u))
print(f"{n} independent exact primitive pairs and all guarded two-source interpolation examples passed.")
