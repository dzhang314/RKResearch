#!/usr/bin/env python3
"""Exact one-read and two-read checks on a doubled missing Jacobi root."""
from itertools import combinations, permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def grid(x):
    weight = x*(1-x)
    q = weight**8
    for _ in range(7):
        q = q.derivative()
    q, rem = divmod(q, weight)
    assert rem.is_zero() and q.degree() == 7
    return q/q[7]


def main():
    p = 103
    F = fq_default_ctx(p, 4, 'w')
    K = fq_default_poly_ctx(F)
    X = K.gen()
    rational_x = fmpq_poly([0, 1])
    rational = grid(rational_x)
    assert all((rational_x*(1-rational_x)*rational*rational_x**j
                ).integral()(1) == 0 for j in range(7))
    B = grid(X)
    assert B == K([F(int(v.numerator) % p)
                   / F(int(v.denominator) % p) for v in rational])
    internal = [a for a, mult in B.roots() if mult == 1]
    assert len(internal) == 7 and len(set(internal)) == 7
    assert all(a != 0 and a != 1 for a in internal)
    nodes = [F(1)] + internal
    inv = [F(0)] + [F(pow(j, -1, p)) for j in range(1, 17)]

    def moment(f, t):
        return sum((f[i]*t**(i+1)*inv[i+1]
                    for i in range(f.degree()+1)), F(0))

    def tail(f, t):
        return moment(f, F(1))-moment(f, t)

    counts = []
    for missing_count in (4, 3):
        n = 0
        for missing in combinations(nodes, missing_count):
            hull = K(1)
            for r in missing:
                hull *= X-r
            available = [t for t in internal if t not in missing]
            for xi in missing:
                q = (X-xi)*hull
                if missing_count == 4:
                    for a in available:
                        assert moment(X*q, a) != 0
                        n += 1
                else:
                    for u, a in permutations(available, 2):
                        l0 = tail((1-X)*q, u)
                        l1 = tail((1-X)*q*X, u)
                        r0 = moment(X*q, a)
                        r1 = moment(X*q*X, a)
                        assert l0*r1-l1*r0 != 0
                        n += 1
        counts.append(n)
    assert counts == [980, 2520]
    print('prime', p, 'split degree 4, eight fixed pools')
    print('four missing: nonzero right reads', counts[0])
    print('three missing: nonzero left/right determinants', counts[1])


if __name__ == '__main__':
    main()
