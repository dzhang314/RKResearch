#!/usr/bin/env python3
"""Ordered fixed-Jacobi grid ranks for six and seven numerical contrasts."""
from itertools import combinations, permutations

from flint import fq_default_ctx, fq_default_poly_ctx


def check(prime, degree):
    F = fq_default_ctx(prime, degree, 'z')
    P = fq_default_poly_ctx(F)
    X = P.gen()
    beta = X*(1-X)
    rod = beta**8
    for _ in range(7):
        rod = rod.derivative()
    D, rem = divmod(rod, beta)
    assert rem == 0 and D.degree() == 7
    D /= D.leading_coefficient()
    nodes = [t for t, m in D.roots() if m == 1]
    assert len(nodes) == 7 and all(t != 0 and t != 1 for t in nodes)
    inv = [F(0)] + [F(pow(n, -1, prime)) for n in range(1, 17)]

    def I(q, t):
        return sum((q[i]*t**(i+1)*inv[i+1] for i in range(q.degree()+1)), F(0))

    def tail(q, t):
        return I(q, F(1))-I(q, t)

    assert all(I(beta*D*X**j, F(1)) == 0 for j in range(7))
    hull = X*(X-1)*D
    for t in [F(0), F(1), *nodes]:
        w, rem = divmod(hull, X-t)
        assert rem == 0 and w(t) != 0 and I(w, F(1)) != 0

    def det(mat):
        if len(mat) == 1:
            return mat[0][0]
        return sum((
            (-1)**j*c*det([row[:j]+row[j+1:] for row in mat[1:]])
            for j,c in enumerate(mat[0]) if c != 0
        ), F(0))

    def reverse(w, a, b):
        return [I(X*w, a), I(X**2*w, a), I(X*(X-a)*w, b)]

    def base(ids, origin):
        q = P(1) if origin else X-1
        for i, t in enumerate(nodes):
            if i not in ids:
                q *= X-t
        return q

    n6 = []
    for origin in (True, False):
        n = 0
        for ids in combinations(range(7), 5 if origin else 6):
            q = base(ids, origin)
            cols = [q*X**k for k in range(3)]
            for i, j in permutations(ids, 2):
                mat = list(map(list, zip(*(reverse(x, nodes[i], nodes[j]) for x in cols))))
                assert det(mat) != 0
                n += 1
        n6.append(n)
    assert n6 == [420, 210]

    n7, lost = 0, 0
    for ids in combinations(range(7), 6):
        q = base(ids, True)
        cols = [q*X**k for k in range(4)]
        for iu, ia, ib in permutations(ids, 3):
            u, a, b = (nodes[i] for i in (iu, ia, ib))
            mat = list(map(list, zip(*(
                reverse(x, a, b)+[tail((1-X)*x, u), tail((1-X)**2*x, u)]
                for x in cols
            ))))
            if det(mat[:4]) == 0:
                lost += 1
                assert any(det([mat[i] for i in rr]) != 0 for rr in combinations(range(5), 4))
            n7 += 1
    assert n7 == 840 and lost == (0 if prime == 103 else 1)
    print('prime', prime, 'split degree', degree, 'v6 origin/exterior', n6,
          'v7 triples', n7, 'first minor failures', lost, 'all ranks full')


if __name__ == '__main__':
    check(103, 4)
    check(1033, 1)
