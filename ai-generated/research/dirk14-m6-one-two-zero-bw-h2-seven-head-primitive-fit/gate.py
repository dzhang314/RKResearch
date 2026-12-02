#!/usr/bin/env python3
"""Independent reductions of a fixed five-node primitive quotient norm."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt, prod
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = argv[1:] == ["direct"]
D = (1, -27, 225, -825, 1485, -1287, 429)


def red(x):
    x = Q(x)
    assert x.denominator % p
    return x.numerator * pow(x.denominator, -1, p) % p


def norm(x):
    return Q(x) if direct else x % p


def scale(a, b):
    assert red(b)
    return Q(a, b) if direct else a * pow(b % p, -1, p) % p


def at(a, x):
    v = 0
    for t in reversed(a):
        v = v * x + t
    return v


def mul(a, b):
    return tuple(norm(sum(a[k] * b[j-k] for k in range(len(a))
                          if 0 <= j-k < len(b)))
                 for j in range(len(a) + len(b) - 1))


def hull(xs):
    if direct:
        n = len(xs)
        return tuple((-1)**(n-k) * sum(prod(c) for c in combinations(xs, n-k))
                     for k in range(n+1))
    f = (1,)
    for x in xs:
        f = mul(f, (-x, 1))
    return f


def primitive(f, x):
    return norm(sum(scale(a*x**(j+1), j+1) for j, a in enumerate(f)))


def cardinal(xs, t):
    f = hull(tuple(a for a in xs if a != t))
    return tuple(scale(c, at(f, t)) for c in f)


def interp(xs, ys):
    n = len(xs)
    if not direct:
        cards = tuple(cardinal(xs, t) for t in xs)
        return tuple(sum(y*L[j] for y, L in zip(ys, cards)) % p for j in range(n))
    eqs = [[Q(x**j) for j in range(n)] + [Q(y)] for x, y in zip(xs, ys)]
    for j in range(n):
        k = next(k for k in range(j, n) if eqs[k][j])
        eqs[j], eqs[k] = eqs[k], eqs[j]
        eqs[j] = [c / eqs[j][j] for c in eqs[j]]
        for k in range(n):
            if k != j:
                w = eqs[k][j]
                eqs[k] = [a-w*b for a, b in zip(eqs[k], eqs[j])]
    return tuple(row[-1] for row in eqs)


def det(M):
    n = len(M)
    if direct:
        return red(sum((-1)**sum(s[i] > s[j] for i in range(n) for j in range(i+1,n)) *
                       prod(M[i][s[i]] for i in range(n))
                       for s in permutations(range(n))))
    M = [list(row) for row in M]
    out = 1
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j] % p), None)
        if k is None:
            return 0
        if k != j:
            out = -out
            M[j], M[k] = M[k], M[j]
        out = out * M[j][j] % p
        for k in range(j+1, n):
            w = scale(M[k][j], M[j][j])
            M[k] = [(a-w*b) % p for a, b in zip(M[k], M[j])]
    return out


def quotient_norm(F, g):
    q = tuple(scale(x, F[4]) for x in F)
    cols = []
    if direct:
        for j in range(4):
            v = [Q(0)] * j + list(g)
            for i in range(len(v)-1, 3, -1):
                a = v[i]
                for k in range(5):
                    v[i-4+k] -= a*q[k]
                assert not v[i]
            cols.append(v[:4])
    else:
        v = [1, 0, 0, 0]
        powers = []
        for _ in range(8):
            powers.append(v)
            v = [((v[i-1] if i else 0)-v[3]*q[i]) % p for i in range(4)]
        cols = [[sum(a*powers[j+k][i] for k, a in enumerate(g)) % p
                 for i in range(4)] for j in range(4)]
    return det(tuple(zip(*cols)))


for p in (1237, 1361, 202751, 202987):
    assert 429 % p and p > 13 and all(p % a for a in range(2, isqrt(p)+1))
    roots = tuple(t for t in range(p) if at(D,t) % p == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*x) for x in hull(roots)) == tuple(x % p for x in D)
    grid = (0,1) + roots
    beta = {t: primitive(cardinal(grid,t), 1) for t in grid}
    products = [1, 1, 1]
    for rho in roots:
        R = tuple(t for t in roots if t != rho)
        f = hull(R)
        xf = (0,) + f
        sf = tuple(a-b for a,b in zip(f+(0,), xf))
        assert red(at(f,0)) and red(at(f,rho))
        fd = tuple(j*f[j] for j in range(1,len(f)))
        T = {t: primitive(xf,t) for t in R+(rho,)}
        S = {t: primitive(sf,1)-primitive(sf,t) for t in R}
        assert all(red(v) for v in T.values())
        F = interp(R, tuple(norm(-beta[t]*at(fd,t)*T[t]*S[t]) for t in R))
        assert red(F[4]) and all(red(at(F,t)) for t in R)
        scale_at = {t: scale(T[t], t*(t-rho)*at(F,t)) for t in R}
        if direct:
            # Synthetic division of F(x)-F(s) in x; every coefficient
            # is a short rational polynomial in the parameter s.
            B = [[Q(0)]*4 for _ in range(4)]
            B[3][0] = F[4]
            for j in range(2,-1,-1):
                B[j] = [F[j+1]] + B[j+1][:3]
            Bs = [[sum(B[k][j]*t**k for k in range(4)) for t in R] for j in range(4)]
        else:
            Bs = [[sum(F[k]*pow(t,k-1-j,p) for k in range(j+1,5)) for t in R]
                  for j in range(4)]
        P = [mul((0,-rho,1), interp(R, tuple(norm(scale_at[t]*B)
                                              for t,B in zip(R,b)))) for b in Bs]
        v = [tuple(scale(primitive(q,t),T[t]) for t in R) for q in P]
        v = [(0,)*5] + v + [(0,)*5]
        # Coefficients in s of the fitted polynomial in the node t.
        G = [interp(R, tuple(norm(t*a-b) for t,a,b in zip(R,v[j+1],v[j])))
             for j in range(5)]
        for j in range(2,5):
            d = quotient_norm(F, tuple(g[j] for g in G))
            assert d, (p,rho,j)
            products[j-2] = products[j-2] * d % p
    print(p, "six fixed rho, primitive-fit quotient norms at degrees 2/3/4", *products)
