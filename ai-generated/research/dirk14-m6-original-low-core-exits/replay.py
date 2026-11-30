#!/usr/bin/env python3
"""Exact finite fixed-Lobatto first-clean contacts by two implementations."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

D = [1, -27, 225, -825, 1485, -1287, 429]
PLACES = {
    1237: ((184, 435, 507, 731, 803, 1054),
           (1076, 92, 274, 260, 135), (1185, 819, 1095, 876, 739)),
    202751: ((8122, 39185, 86172, 116580, 163567, 194630),
             (101454, 75071, 94300, 111446, 161665),
             (13650, 31435, 86910, 114867, 104339)),
}
CASES = [(False, 2), (False, 3), (False, 4), (True, 2), (True, 3)]
COUNTS = (90, 120, 90, 90, 120)


def eval_poly(f, a, p):
    s = 0
    for b in f[::-1]:
        s = (s*a+b) % p
    return s


def mod_poly(nodes, p):
    c = [1]
    for r in nodes:
        d = [0]*(len(c)+1)
        for i, z in enumerate(c):
            d[i] = (d[i]-r*z) % p
            d[i+1] = (d[i+1]+z) % p
        c = d
    return c


def J_mod(f, a, n, p):
    return sum(c*pow(a, i+n+1, p)*pow(i+n+1, -1, p)
               for i, c in enumerate(f)) % p


def J_fraction(roots, a, n):
    # Expand by elementary symmetric polynomials, not the update above.
    d = len(roots)
    return sum(F((-1)**k*sum(map(prod, combinations(roots, k))) *
                 a**(d-k+n+1), d-k+n+1) for k in range(d+1))


def residue(r, p):
    return r.numerator * pow(r.denominator, -1, p) % p


for p, (roots, expected, expected_clear) in PLACES.items():
    assert all(p % i for i in range(2, isqrt(p)+1))
    assert len(roots) == len(set(roots)) == 6
    assert all(a and eval_poly(D, a, p) == 0 for a in roots)
    assert [(429*z) % p for z in mod_poly(roots, p)] == [z % p for z in D]
    assert 429 % p and 840 % p
    products, cleared_products, counts = [], [], []
    for affine, d in CASES:
        items, items_clear = [], []
        for a in roots:
            candidates = (0,) + tuple(b for b in roots if b != a)
            for f in combinations(candidates, d):
                j = [J_mod(mod_poly(f, p), a, n, p) for n in (1, 2, 3)]
                j2 = [J_fraction(f, a, n) for n in (1, 2, 3)]
                assert j == [residue(z, p) for z in j2]
                v = (j[0]*j[2] - j[1]**2) % p if affine else j[0]
                vf = j2[0]*j2[2] - j2[1]**2 if affine else j2[0]
                clear = vf * 840**(2 if affine else 1)
                assert clear.denominator == 1 and residue(vf, p) == v
                assert v != 0
                items.append(v)
                items_clear.append(clear.numerator % p)
        counts.append(len(items))
        products.append(prod(items) % p)
        cleared_products.append(prod(items_clear) % p)
    assert tuple(counts) == COUNTS
    assert tuple(products) == expected
    assert tuple(cleared_products) == expected_clear
    print(f"p={p} six simple roots; counts={counts}; primitive products={products}; "
          f"cleared products={cleared_products}; modular/Fraction entrywise agree")
print("PASS: two fixed split places; no moving parameters reduced")
