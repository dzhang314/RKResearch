#!/usr/bin/env python3
"""Fixed primitive checks: exact Fraction synthetic division and independent modular hulls."""
from fractions import Fraction
from math import isqrt, prod

D = (1, -27, 225, -825, 1485, -1287, 429)
PLACES = (1237, 1361, 202751, 202987)
CLEAR = 840


def hor(f, x, p):
    s = 0
    for c in reversed(f):
        s = (c+x*s) % p
    return s


def hull(rs, p):
    f = [1]
    for r in rs:
        g = [0]*(len(f)+1)
        for j, c in enumerate(f):
            g[j] = (g[j]-r*c) % p
            g[j+1] = (g[j+1]+c) % p
        f = g
    return f


def quotient(r):
    # The quotient polynomial is specialized after symbolic synthetic division.
    q = [D[-1]]
    for c in reversed(D[1:-1]):
        q.append(c+r*q[-1])
    return tuple(reversed(q))


def run():
    for p in PLACES:
        assert all(p % d for d in range(2, isqrt(p)+1))
        roots = [r for r in range(p) if hor(D, r, p) == 0]
        assert len(roots) == len(set(roots)) == 6 and 0 not in roots and 1 not in roots
        assert [D[-1]*ci % p for ci in hull(roots, p)] == [c % p for c in D]
        contacts = {False: [], True: []}
        for b in roots:
            modular = hull([r for r in roots if r != b], p)
            exact = quotient(b)
            assert [D[-1]*ci % p for ci in modular] == [ci % p for ci in exact]
            assert hor(exact, b, p) != 0
            for a in roots:
                x = sum(Fraction(c*a**(i+2), i+2) for i,c in enumerate(exact))
                n = x*CLEAR
                y = sum(c*pow(a,i+2,p)*pow(i+2,-1,p)
                        for i,c in enumerate(modular)) % p
                assert n.denominator == 1 and y
                assert n.numerator % p == CLEAR*D[-1]*y % p
                contacts[a == b].append(n.numerator % p)
        assert (len(contacts[False]),len(contacts[True])) == (30,6)
        print(f"{p}: roots {roots}; distinct 30 product {prod(contacts[False])%p}; diagonal 6 product {prod(contacts[True])%p}")


if __name__ == "__main__":
    run()
