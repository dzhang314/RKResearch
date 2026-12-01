#!/usr/bin/env python3
"""Characteristic-zero fractional checks of the fixed Lobatto identities."""
from fractions import Fraction as F
from math import comb

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def add(a, b):
    c = [F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i] += x
    for i,x in enumerate(b): c[i] += x
    return trim(c)

def sc(a,t): return trim([F(t)*x for x in a])

def mul(a,b):
    if not a or not b: return []
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j] += x*y
    return trim(c)

def rem(a,b):
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        a = add(a,[F(0)]*shift+sc(b,-a[-1]/b[-1]))
    return a

def deriv(a): return [i*a[i] for i in range(1,len(a))]

def at(a,t):
    v=F(0)
    for x in reversed(a): v=v*t+x
    return v

# Expansion and independent shifted three-term recurrence.
L = [[F((-1)**(n-k)*comb(n,k)*comb(n+k,k)) for k in range(n+1)] for n in range(8)]
for n in range(1,7):
    assert sc(L[n+1],n+1) == add(sc(mul([-1,2],L[n]),2*n+1),sc(L[n-1],-n))
d = sc(deriv(L[7]),F(1,56))
h = add(L[5],sc(L[7],-1))
assert h[0] == 0
p = h[1:]
assert at(d,0) == at(d,1) == 1 and d[-1] == 429
assert at(p,0) == -26 and at(p,1) == 0
assert h == sc(mul([0,1,-1],deriv(L[6])),F(13,21))
assert rem(add(h,sc(mul([0,1,-1],L[7]),F(26,3))),d) == []
assert rem(add(mul([0,1,-1],deriv(d)),L[7]),d) == []
m = mul([0,-1,1],d)
mp = deriv(m)
# Coefficient t^j from the integrated synthetic quotient m(x)/(x−t).
im = [sum((m[k]/(k-j) for k in range(j+1,len(m))),F(0))
      for j in range(len(m)-1)]
assert all(at(im,t) == at(mp,t)/56 for t in (0,1))
assert rem(add(sc(mul(mul(L[7],L[7]),im),56),sc(mp,-1)),d) == []
assert rem(add(sc(mul(mul([0,1],p),deriv(d)),84),sc(mul(L[7],L[7]),-13*56)),d) == []
assert F(13,84)-F(-26,56) == F(13,21)
print("exact Fraction: Legendre/derivative congruences, fixed Lobatto weights and residue 13/84, endpoint discrepancy 13/21")
