#!/usr/bin/env python3
"""Fixed-grid arithmetic for the real M5 cubic-hiding proof; no tableau reduction."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod

p = 1361
D = [1, -27, 225, -825, 1485, -1287, 429]

def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out

def hull(xs):
    r = [1]
    for x in xs:
        r = mul(r, [-x, 1])
    return r

def ev(f, x):
    return sum(a*pow(x, i, p) for i, a in enumerate(f)) % p

def jm(f, shift, x):
    return sum(a*pow(x, i+shift+1, p)*pow(i+shift+1, -1, p)
               for i, a in enumerate(f)) % p

def det(m):
    a = [row[:] for row in m]
    r = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            r = -r
        u = a[i][i] % p
        r = r*u % p
        for j in range(i+1, len(a)):
            q = a[j][i]*pow(u, -1, p) % p
            for k in range(i, len(a)):
                a[j][k] = (a[j][k]-q*a[i][k]) % p
    return r % p

def legendre(n, i):
    return (-1)**(n+i)*comb(n, i)*comb(n+i, i) if i <= n else 0

def it(f, j):
    return sum(Fraction(a, i+j+1) for i, a in enumerate(f))

L7 = [legendre(7, j) for j in range(8)]
H = [legendre(6, j)+L7[j] for j in range(8)]
assert [(i+1)*L7[i+1] for i in range(7)] == [56*a for a in D]
assert all(it(mul(D,[0,1,-1]), j) == 0 for j in range(6))
assert H[0] == 0 and sum(H) == 2 and all(it(H,j) == 0 for j in range(6))
assert all(p % d for d in range(2, 37)) and 429 % p
roots = [a for a in range(p) if ev(D,a) == 0]
assert roots == [228, 425, 610, 752, 937, 1134]
assert all((1-a) % p in roots for a in roots)
assert all(ev(H,a) for a in roots)
grid = [0,1] + roots

cardinal = []
for a,b,t in permutations(roots,3):
    f = hull(x for x in grid if x != t)
    cardinal.append((jm(f,0,a)*ev(H,b)-jm(f,0,b)*ev(H,a)) % p)
assert len(cardinal) == 120 and prod(cardinal) % p == 305

reverse = []
for R in combinations(roots,3):
    f = hull(R)
    for a in roots + [1]:
        if a not in R:
            reverse.append((jm(f,1,a)*jm(f,3,a)-jm(f,2,a)**2) % p)
assert len(reverse) == 80 and prod(reverse) % p == 1272

terminal = []
for a,b in permutations(roots,2):
    rows = [([0,1],a,0), ([0,0,1],a,0), ([0,0,0,1],a,ev(H,a)),
            ([0,-a,1],b,0), ([0,0,-a,1],b,ev(H,b)),
            ([0,a*b,-a-b,1],1,ev(H,1))]
    terminal.append(det([[jm(f,j,t) for j in range(5)]+[ell] for f,t,ell in rows]))
assert len(terminal) == 30 and prod(terminal) % p == 520
print('exact rational Jacobi/Legendre identities; split roots', roots)
print('ordered q-zero cardinal triples: 120; product 305 modulo 1361')
print('root-triple / reflected pivot tests: 80; product 1272 modulo 1361')
print('fixed two-proper + terminal quartic six-read tests: 30; product',
      prod(terminal) % p, 'modulo 1361')
