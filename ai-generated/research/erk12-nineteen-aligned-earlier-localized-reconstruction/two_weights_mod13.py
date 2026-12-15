#!/usr/bin/env python3
"""Sections 9 and 19: row minors for X^e (1-X)^d dX, reduced modulo 13."""
p = 13

def check(e, d, f, g):
    assert d in (0, 1) and all(len(h) == 13 and h[0] % p for h in (f, g))
    for x in range(p):
        # Start with the integrals of X^(j+e) F(X;x). Multiply by 1-X if d=1.
        m = [sum(c * x**i * pow(j+e+5-i, -1, p)
                 for i, c in enumerate((40, -118, 126, -57, 9))) % p
             for j in range(6+d)]
        if d:
            m = [s-t for s,t in zip(m, m[1:])]

        # Cross product of the first two rows, shared by both determinants.
        u, v, w, y = m[:4]
        cross = (v*y-w*w, v*w-u*y, u*w-v*v)
        for j, h in ((2, f), (3, g)):
            det = sum(c * m[j+k] for k, c in enumerate(cross))
            # Degree <= 12, so thirteen values suffice for coefficient equality.
            assert det % p == sum(c*x**i for i, c in enumerate(reversed(h))) % p

    # Descending coefficients, Euclidean algorithm (not just a root test).
    a, b = list(f), list(g)
    while b:
        while len(a) >= len(b):
            scale = a[0] * pow(b[0], -1, p)
            for i, c in enumerate(b):
                a[i] = (a[i] - scale*c) % p
            while a and not a[0]:
                a.pop(0)
        a, b = b, a
    assert len(a) == 1 and a[0]

if __name__ == "__main__":
    expected = [
        [[1,3,10,2,7,3,1,12,11,11,8,8,3], [5,4,10,8,4,12,0,12,0,5,4,9,1]],
        [[3,4,8,4,4,6,3,1,10,7,11,2,3], [11,1,5,3,0,7,0,8,12,9,6,2,6]],
    ]
    for e in (0, 1):
        check(e, 1, *expected[e])
        print(f'eps={e} mod 13: both degrees 12; gcd degree 0')
