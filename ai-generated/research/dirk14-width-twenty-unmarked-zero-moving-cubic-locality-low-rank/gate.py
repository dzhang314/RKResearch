#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
import sys

fast = sys.argv[1] == 'fast'
p = 643 if fast else 673
L7 = [1, -56, 756, -4200, 11550, -16632, 12012, -3432]
assert all(p % a for a in range(2, int(p**0.5)+1))
assert L7[-1] % p and all(a % p for a in range(1, 8))

def ev(P, z):
    if fast:
        t = 0
        for a in reversed(P):
            t = (z*t + a) % p
        return t
    return sum(a * pow(z, k, p) for k, a in enumerate(P)) % p

nodes = tuple(z for z in range(p) if ev(L7, z) == 0)
assert len(nodes) == 7 and 0 not in nodes and 1 not in nodes
assert all(ev([i*L7[i] for i in range(1, 8)], z) for z in nodes)
for a, b in permutations(nodes, 2):
    others = [z for z in nodes if z != b]
    if fast:
        P = [1]
        for z in others:
            Q = [0]*(len(P)+1)
            for i, u in enumerate(P):
                Q[i], Q[i+1] = (Q[i]-z*u)%p, (Q[i+1]+u)%p
            P = Q
    else:
        P = [(-1)**(6-i)*sum(prod(C) for C in combinations(others, 6-i)) for i in range(7)]
    assert ev([0]+[u*pow(i+1, -1, p) for i, u in enumerate(P)], a)
print('all 42 ordered Gaussian cardinal primitives nonzero in a complete simple split reduction')

for k, delta in product(range(5), range(4)):
    n = 17-k-delta
    assert (9-delta)+(6-k) == n-2
    assert (n-4) - 2*(7-delta) == delta-k-1
    for s in range(delta+1):
        off = n-s
        assert off > 16-k-2*delta
        for bad in range(min(delta, k)+1):
            if delta-k-1 >= 0:
                assert delta-bad > delta-k-1
if fast:
    import sympy as S
    a, b, m, h = S.symbols('a b m h')
    u, v = -m*b/(a-b), m*a/(a-b)
    assert S.cancel(u*(h+a)**2+v*(h+b)**2-m*h*h+m*a*b) == 0
else:
    for a,b,h,m in product(range(-2,3), repeat=4):
        if a == b:
            continue
        u = F(-m*b,a-b); v = F(m*a,a-b)
        assert u+v == m and u*a+v*b == 0
        assert u*(h+a)**2+v*(h+b)**2-m*h*h == -m*a*b
print('effective pole count, cubic degree and root budgets, and actual shifted-square identity checked')
