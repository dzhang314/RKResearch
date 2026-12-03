#!/usr/bin/env python3
"""Two ordinary primitive stops at every 3/4-subset of the Legendre grid."""
from itertools import combinations
from math import comb

from flint import fq_default_ctx, fq_default_poly_ctx


def check(prime, degree):
    F = fq_default_ctx(prime, degree, "z")
    P = fq_default_poly_ctx(F)
    X = P.gen()
    D = P([(-1)**j * comb(8, j) * comb(8+j, j) for j in range(9)])
    assert D.degree() == 8
    D /= D.leading_coefficient()
    roots = D.roots()
    assert len(roots) == 8 and all(m == 1 for _, m in roots)
    nodes = [a for a, _ in roots]
    assert all(a != 0 and a != 1 for a in nodes)
    inv = [F(0)] + [F(pow(k, -1, prime)) for k in range(1, 17)]

    def primitive(q, a):
        return sum((q[j] * a**(j+1) * inv[j+1]
                    for j in range(q.degree()+1)), F(0))

    assert all(primitive(D * X**j, F(1)) == 0 for j in range(8))
    for a in nodes:
        ell, rem = divmod(D, X-a)
        assert rem == 0 and ell(a) != 0
        assert primitive(ell, F(1)) != 0

    counts = []
    for size in (3, 4):
        count = 0
        for subset in combinations(range(8), size):
            Q = P(1)
            for i, a in enumerate(nodes):
                if i not in subset:
                    Q *= X-a
            for i in subset:
                a = nodes[i]
                q0 = primitive(Q, a)
                q1 = primitive(X*Q, a)
                if size == 3:
                    assert q0 != 0 or q1 != 0
                else:
                    q2 = primitive(X**2*Q, a)
                    assert q0*q2-q1*q1 != 0
                count += 1
        counts.append(count)
    assert counts == [168, 280]
    print(f"{prime} degree {degree}: eight nonzero cardinal weights;"
          " 168 three-contrast pairs and 280 four-contrast determinants passed")


if __name__ == "__main__":
    check(103, 6)
    check(127, 2)
