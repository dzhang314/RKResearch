#!/usr/bin/env python3
"""Right and missing-label moment ranks on the eight-node beta grid."""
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
    rX = fmpq_poly([0, 1])
    J = grid(rX)
    assert all((rX*(1-rX)*J*rX**j).integral()(1) == 0
               for j in range(7))
    B = grid(X)
    assert B == K([F(int(v.numerator) % p)
                   / F(int(v.denominator) % p) for v in J])
    internal = [a for a, mult in B.roots() if mult == 1]
    assert len(internal) == 7 and len(set(internal)) == 7
    assert all(a != 0 and a != 1 for a in internal)
    nodes = [F(1)] + internal
    inv = [F(0)] + [F(pow(j, -1, p)) for j in range(1, 17)]

    def moment(q, t):
        return sum((q[j]*t**(j+1)*inv[j+1]
                    for j in range(q.degree()+1)), F(0))

    def tail(q, u):
        return moment(q, F(1))-moment(q, u)

    def det(a, b, c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1])
                + a[1]*(b[2]*c[0]-b[0]*c[2])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))

    two = left = right = 0
    for missing in combinations(nodes, 3):
        G = K(1)
        for t in missing:
            G *= X-t
        available = [t for t in internal if t not in missing]

        def L(u):
            return [tail((1-X)*G*X**j, u) for j in range(3)]

        def R(a):
            return [moment(X*G*X**j, a) for j in range(3)]

        for a in available:
            r0, r1, r2 = R(a)
            assert r0*r2-r1*r1 != 0
            two += 1
        for u, a in permutations(available, 2):
            for beta in missing:
                if beta != 1:
                    assert det(L(u), R(a), L(beta)) != 0
                    left += 1
                assert det(L(u), R(a), R(beta)) != 0
                right += 1
    assert (two, left, right) == (245, 2100, 2520)
    print('prime 103 split degree 4, two-right / missing-left / missing-right',
          two, left, right, 'all nonzero')


if __name__ == '__main__':
    main()
