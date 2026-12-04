#!/usr/bin/env python3
"""Two true right tests and one hidden blind clock on the fixed eight-pool grid."""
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

    def tail(q, u):
        return moment(q, F(1))-moment(q, u)



    pair_tests = one_tests = strips = 0
    for missing in combinations(nodes,2):
        G = (X-missing[0])*(X-missing[1])
        for a in internal:
            if a in missing: continue
            r0,r1,r2 = [moment(G*X**(j+1),a) for j in range(3)]
            assert r0*r2-r1*r1 != 0
            pair_tests += 1
    for m in nodes:
        G = X-m
        for a in internal:
            if a == m: continue
            r0,r1,r2,r3 = [moment(G*X**(j+1),a) for j in range(4)]
            assert r0*r2-r1*r1 != 0
            Q=G*K([r1*r3-r2*r2, r2*r1-r0*r3, r0*r2-r1*r1])
            assert Q.degree() == 3
            one_tests += 1
            for u in internal:
                if u == m or u == a: continue
                weight=K(1) if m == 1 else X-1
                d0,d1,d2=[tail(weight*Q*X**j,u) for j in range(3)]
                assert d0*d2-d1*d1 != 0
                strips += 1
    assert (pair_tests, one_tests, strips) == (147,49,252)
    print("Prime 103 exact two-right affine determinants, cubic cofactors and one-blind masked pairs:", pair_tests, one_tests, strips, "all nonzero.")
if __name__ == "__main__":
    main()
