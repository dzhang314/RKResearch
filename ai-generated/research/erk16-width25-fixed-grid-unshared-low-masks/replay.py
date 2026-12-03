#!/usr/bin/env python3
"""Exact fixed-grid right, left/right, and two-left tests."""
from itertools import combinations, permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def jacobi(x):
    weight = x*(1-x)
    q = weight**8
    for _ in range(7):
        q = q.derivative()
    q, rem = divmod(q, weight)
    assert rem.is_zero() and q.degree() == 7
    return q/q[7]


def check(p, degree):
    F = fq_default_ctx(p, degree, 'w')
    K = fq_default_poly_ctx(F)
    X = K.gen()
    rX = fmpq_poly([0, 1])
    J = jacobi(rX)
    assert all((rX*(1-rX)*J*rX**j).integral()(1) == 0
               for j in range(7))
    B = jacobi(X)
    assert B == K([F(int(v.numerator) % p)
                   / F(int(v.denominator) % p) for v in J])
    internal = [a for a, mult in B.roots() if mult == 1]
    assert len(internal) == 7 and len(set(internal)) == 7
    assert all(a != 0 and a != 1 for a in internal)
    grid = [F(1)] + internal
    inv = [F(0)] + [F(pow(j, -1, p)) for j in range(1, 17)]

    def moment(q, t):
        return sum((q[j]*t**(j+1)*inv[j+1]
                    for j in range(q.degree()+1)), F(0))

    def tail(q, u):
        return moment(q, F(1))-moment(q, u)

    n3 = n4 = n5 = 0
    for missing_degree in (5, 4, 3):
        for missing in combinations(grid, missing_degree):
            G = K(1)
            for t in missing:
                G *= X-t
            available = [t for t in internal if t not in missing]
            if missing_degree == 5:
                for a in available:
                    assert moment(X*G, a) != 0
                    n3 += 1
            elif missing_degree == 4:
                for u, a in permutations(available, 2):
                    l0, l1 = [tail((1-X)*G*X**k, u) for k in (0, 1)]
                    r0, r1 = [moment(X*G*X**k, a) for k in (0, 1)]
                    assert l0*r1-l1*r0 != 0
                    n4 += 1
            else:
                for u in available:
                    l0, l1, l2 = [tail((1-X)*G*X**k, u) for k in (0, 1, 2)]
                    assert l0*l2-l1*l1 != 0
                    n5 += 1
    assert (n3, n4, n5) == (147, 630, 245)
    print('prime', p, 'split degree', degree,
          'right | left/right | two-left', n3, n4, n5, 'all nonzero')


if __name__ == '__main__':
    check(103, 4)
    check(1033, 1)
