#!/usr/bin/env python3
"""Exact cofactor-gcd checks for the fixed-grid shared-clock cubic."""
from itertools import combinations, permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def rational_grid():
    x = fmpq_poly([0, 1])
    beta = x*(1-x)
    rod = beta**8
    for _ in range(7):
        rod = rod.derivative()
    q, r = divmod(rod, beta)
    assert r.is_zero() and q.degree() == 7
    q /= q[7]
    assert all((beta*q*x**k).integral()(1) == 0 for k in range(7))
    return q


def check(p, degree, true_origin, expected, expected_drop):
    F = fq_default_ctx(p, degree, 'w')
    K = fq_default_poly_ctx(F)
    X = K.gen()
    beta = X*(1-X)
    rod = beta**8
    for _ in range(7):
        rod = rod.derivative()
    B, r = divmod(rod, beta)
    assert r.is_zero() and B.degree() == 7
    B /= B[7]
    rational = rational_grid()
    assert B == K([F(int(v.numerator) % p)
                   / F(int(v.denominator) % p) for v in rational])
    roots = [a for a, mult in B.roots() if mult == 1]
    assert len(roots) == 7 and len(set(roots)) == 7
    assert all(a != 0 and a != 1 for a in roots)
    inv = [F(0)] + [F(pow(j, -1, p)) for j in range(1, 17)]

    def moment(f, t):
        return sum((f[i]*t**(i+1)*inv[i+1]
                    for i in range(f.degree()+1)), F(0))

    def tail(f, t):
        return moment(f, F(1))-moment(f, t)

    def cross(a, b):
        return [a[1]*b[2]-a[2]*b[1],
                a[2]*b[0]-a[0]*b[2],
                a[0]*b[1]-a[1]*b[0]]

    n = loss = 0
    # X is the symbolic curve variable for moments; after taking a
    # moment the same polynomial ring is used for the parameter chi.
    for u, z, b in permutations(roots, 3):
        missing = [t for t in roots if t not in (u, z, b)] if true_origin else [F(0)]
        for m in missing:
            basis = [(X-m)*X**j for j in range(3)]
            right = [(1-X, z), ((1-X)**2, z), ((1-X)*(z-X), b)]
            rows = [[K([-tail(weight*q*X, t), tail(weight*q, t)])
                     for q in basis] for weight, t in right]
            cofs = [cross(rows[i], rows[j])
                    for i, j in combinations(range(3), 2)]
            determinant = sum((a*b for a, b in zip(rows[0], cofs[-1])), K(0))
            assert not determinant.is_zero()
            assert determinant.degree() <= 3
            loss += int(determinant.degree() < 3)
            left = [[moment(X**j*q, u) for q in basis] for j in range(4)]
            g = determinant
            for cof in cofs:
                d0, d1, d2, d3 = [sum((K(a)*b for a, b in zip(row, cof)), K(0))
                                    for row in left]
                g = g.gcd(d1*d3-d2*d2)
                if not true_origin:
                    g = g.gcd(d0*d2-d1*d1).gcd(d0*d3-d1*d2)
            assert g.is_one()
            n += 1
    assert n == expected and loss == expected_drop
    print('prime', p, 'split degree', degree, 'origin',
          'contrast' if true_origin else 'seed', 'unit gcds', n,
          'determinant degree drops', loss)


if __name__ == '__main__':
    check(103, 4, True, 840, 0)
    check(103, 4, False, 210, 5)
    check(1033, 1, False, 210, 0)
