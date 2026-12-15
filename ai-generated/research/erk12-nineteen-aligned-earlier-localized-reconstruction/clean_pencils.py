"""Exact rank-three neutral-room exclusion of §16. Standard library only."""

from itertools import islice
from math import isqrt, prod

# Ascending coefficients. D = 7F - L.
D = (-1, 35, -280, 840, -1050, 462)
F = (0, -1, 20, -120, 300, -330, 132)
L = (1, -42, 420, -1680, 3150, -2772, 924)
assert tuple(7 * f - l for f, l in zip(F, L)) == (*D, 0)


def evaluate(a, x, p):
    y = 0
    for c in reversed(a):
        y = (x * y + c) % p
    return y


def hull(roots, p):
    a = [1]
    for x in roots:
        a = [(-x * a[0]) % p] + [(u - x * v) % p for u, v in zip(a, a[1:])] + [1]
    return a


def primitive(a, x, p):
    """J[X a(X)] at x."""
    return sum(c * pow(i+2, -1, p) * pow(x, i+2, p)
               for i, c in enumerate(a)) % p


def determinants(roots, trace, p):
    # Distinct roots in the split residue fibre; over characteristic zero
    # the products range over root indices and are symmetric polynomials.
    assert len(set(roots)) == len(roots)
    t = {x: evaluate(trace, x, p) for x in roots}
    a = b = 1
    for z in roots:
        k = hull((v for v in roots if v != z), p)
        K = {r: primitive(k, r, p) for r in roots}
        for y in roots:
            if y == z:
                continue
            e = hull((v for v in roots if v not in (y, z)), p)
            for x in roots:
                if x in (y, z):
                    continue
                E_x, E_y = primitive(e, x, p), primitive(e, y, p)
                a = a * (t[x] * E_y - t[y] * E_x) * pow(y-x, -1, p) % p
                if x < y:
                    # The divided determinant is unchanged on swapping x,y.
                    n = (K[x] * t[y] * t[z] * (z-y)
                         + K[y] * t[z] * t[x] * (x-z)
                         + K[z] * t[x] * t[y] * (y-x))
                    b = b * n * pow((y-x) * (z-x) * (z-y), -1, p) % p
    return a, b


def split_fibres(p):
    seen = {}
    for x in range(p):
        d = evaluate(D, x, p)
        if d:
            u = -evaluate(F, x, p) * pow(d, -1, p) % p
            r = seen.setdefault(u, [])
            r.append(x)
            if len(r) == 6:
                yield u, r
                del seen[u]


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def interpolate(xs, ys, p):
    c = [0] * len(xs)
    for i, (x, y) in enumerate(zip(xs, ys)):
        h = hull(xs[:i] + xs[i+1:], p)
        u = y * pow(evaluate(h, x, p), -1, p) % p
        c = [(v + u * w) % p for v, w in zip(c, h)]
    return trim(c)


def gcd(a, b, p):
    a, b = a[:], b[:]
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            k = len(a) - len(b)
            u = a[-1] * inv % p
            for i, v in enumerate(b):
                a[k+i] = (a[k+i] - u * v) % p
            trim(a)
        a, b = b, a
    return [v * pow(a[-1], -1, p) % p for v in a]


def check():
    p = 900001
    assert all(p % d for d in range(2, isqrt(p)+1))
    assert 132 % p and 462 % p and prod(range(2, 8)) % p
    xs, roots = zip(*islice(split_fibres(p), 165))
    assert len(xs) == len(set(xs)) == 165
    assert xs[:4] == (506531, 29732, 527363, 638719)
    assert all(hull(r, p) == [(f+u*d)*pow(132, -1, p) % p
                              for f, d in zip(F, (*D, 0))]
               for u, r in zip(xs, roots))
    a, b = zip(*(determinants(r, D, p) for r in roots))
    A, B = (interpolate(xs[:n], values[:n], p)
            for n, values in ((161, a), (81, b)))
    assert all(evaluate(A, u, p) == v for u, v in zip(xs, a))
    assert all(evaluate(B, u, p) == v for u, v in zip(xs, b))
    assert (len(A), A[-1], len(B), B[-1]) == (161, 702571, 81, 725580)
    assert gcd(A, B, p) == [1]
    print("six-root pencil mod 900001: degrees 160 and 80, gcd 1")

    p = 1489
    assert all(p % d for d in range(2, isqrt(p)+1))
    r = tuple(x for x in range(p) if not evaluate(D, x, p))
    assert r == (84, 327, 475, 1071, 1294)
    assert hull(r, p) == [d * pow(D[-1], -1, p) % p for d in D]
    # The first unit product alone is enough in the degree-five case.
    assert determinants(r, L, p) == (1139, 347)
    print("degree-five case mod 1489: divided products 1139 and 347")


if __name__ == "__main__":
    check()
