#!/usr/bin/env python3
"""Two exact routes for genuine early two-clock primitive values."""
from fractions import Fraction as F
from itertools import product
import sys

assert sys.argv[1:] in ([],["fast"],["direct"])
direct = sys.argv[1:] == ["direct"]

def solve(a,t):
    # Direct exact elimination for the moments on c,c^2.
    e1 = t**2/2
    e2 = t**3/3
    pivot = t*t-a*t
    q = (e2-a*e1)/pivot
    p = (e1-t*q)/a
    return p,q

count = singular = repeats = 0
for a,t in product(map(F,[-5,-2,1,3,7]),map(F,[-10,-5,-4,-3,-2,-1,1,2,3,4,5,6,7,14])):
    if t==a:
        continue
    den = 6*(t-a)
    p0,q0 = t**3/(a*den),t*(2*t-3*a)/den
    p,q = solve(a,t) if direct else (p0,q0)
    assert (p,q)==(p0,q0)
    h0 = a**3/6
    v = p*h0
    k4 = t**3*(t-2*a)/12
    k5 = t**3*(4*t*t-5*a*t-5*a*a)/30
    if direct:
        assert p*a**3+q*t**3-t**4/4 == k4
        assert p*a**4+q*t**4-t**5/5 == k5
    else:
        f0 = t**4/4-(a+t)*t**3/3+a*t*t**2/2
        f1 = t**5/5-(a+t)*t**4/4+a*t*t**3/3
        assert -f0 == k4 and -f1+(a+t)*k4 == k5
    assert v==a*a*t**3/(36*(t-a)) != 0
    B = 3*(t-2*a)*(t-a)/(a*a)
    assert k4==B*v
    if B == 0:
        assert t==2*a and k5==4*a**5/15 != 0
        singular += 1
    for pprior in [F(-7,3), F(2,11),F(17,5)]:
        diagonal = q-pprior
        if direct:
            assert p*a+(pprior+diagonal)*t == t*t/2
            assert p*a*a+(pprior+diagonal)*t*t == t**3/3
            assert p*a**3+pprior*t**3+diagonal*t**3-t**4/4 == k4
            assert p*a**4+pprior*t**4+diagonal*t**4-t**5/5 == k5
        else:
            assert diagonal+pprior == q and pprior != 0
            # Independent moment reconstruction through the monic two-node hull.
            assert p*a**3+q*t**3 == (a+t)*t**3/3-a*t*t**2/2
            assert p*a**4+q*t**4 == (a+t)*(k4+t**4/4)-a*t*t**3/3
        repeats += 1
    assert (a/2)*a**3-a**4/4 == (3*a/2)*h0
    assert (a/2)*a**4-a**5/5 == (9*a*a/5)*h0
    count+=1
assert count==65 and repeats==195 and singular==5
print(f"Exact first two clock assignments: {count}; genuine physical repeat-tap splits: {repeats}; B4-zero/B5-live linear fallbacks: {singular}.")
