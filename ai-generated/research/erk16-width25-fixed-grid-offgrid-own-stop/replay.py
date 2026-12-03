#!/usr/bin/env python3
"""Two fixed-grid outer stops and one right stop at the free root."""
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

    def tail(q, t):
        return moment(q, F(1))-moment(q, t)

    n = 0
    for missing in combinations(nodes, 3):
        G = K(1)
        for t in missing:
            G *= X-t
        available = [t for t in internal if t not in missing]
        for u, a in permutations(available, 2):
            l = [tail((1-X)*G*X**j, u) for j in range(3)]
            r = [moment(X*G*X**j, a) for j in range(3)]
            C = K([l[1]*r[2]-l[2]*r[1],
                   l[2]*r[0]-l[0]*r[2],
                   l[0]*r[1]-l[1]*r[0]])
            assert C.degree() == 2
            P = G*C
            divided = K([P[j]*inv[j+2] for j in range(P.degree()+1)])
            assert C.gcd(divided).is_one()
            n += 1
    assert n == 840
    print('prime 103 split degree 4, full cofactor degree and unit own-stop gcds:', n)


if __name__ == '__main__':
    main()
