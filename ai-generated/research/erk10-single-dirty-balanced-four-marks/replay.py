#!/usr/bin/env python3
"""Complete split-prime tests for the balanced repeated-outgoing proof."""
from fractions import Fraction as F
from itertools import permutations
from math import prod

PRIME=227
def L(x): return 42*x**4-84*x**3+56*x*x-14*x+1
def mu(k): return F(2,(k+1)*(k+2)*(k+3))
def mr(x):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,PRIME)%PRIME
def mixed(p,w,e):
    # Coefficients of JB at degrees 2,3,4,5 in ascending order.
    cs=[-F(p*p*w,4),F(p*p+3*p*w,6),-F(3*p+2*w,8),F(1,5)]
    return sum(c*(mu(k+2)-2*e*mu(k+1)+e*e*mu(k))
               for k,c in enumerate(cs,2))
roots=[i for i in range(PRIME) if L(i)%PRIME==0]
assert roots==[24,51,177,204]
doubling=[mr(L(F(p,2))) for p in roots]
assert len(doubling)==4 and all(doubling)
print("L(p/2) (full split order)",doubling,"product",prod(doubling)%PRIME)
a=[]
for p,w,e in permutations(roots,3):
    v=mr(mixed(p,w,e))
    assert v
    a.append(v)
    print(p,w,e,v)
assert len(a)==24
print("mixed product",prod(a)%PRIME)
