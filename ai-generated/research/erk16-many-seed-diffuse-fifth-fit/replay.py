#!/usr/bin/env python3
"""Exact constant-factor right stops at every allowed beta grid node."""
from itertools import combinations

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


    checked = {"internal": 0, "endpoint": 0}
    for absent in combinations(nodes, 3):
        G = K(1)
        for z in absent:
            G *= X-z
        for a in nodes:
            if a not in absent:
                assert not moment(X*G,a).is_zero()
                checked["endpoint" if a == 1 else "internal"] += 1
    assert checked == {"internal": 245, "endpoint": 35}
    print("Prime 103: 245 internal and 35 endpoint fixed-grid right stops are all nonzero.")

if __name__ == "__main__":
    main()
