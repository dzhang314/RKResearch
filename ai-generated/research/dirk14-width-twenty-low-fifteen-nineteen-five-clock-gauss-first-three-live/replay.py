#!/usr/bin/env python3
"""Exact fixed Gaussian roles for the five-clock early-head-dead case."""
from functools import reduce
from itertools import permutations
from math import comb, isqrt
import sys


def verify(p, direct):
    assert p > 8 and all(p % d for d in range(2, isqrt(p) + 1))

    def norm(a):
        a = [v % p for v in a]
        while a and not a[-1]:
            a.pop()
        return a

    def inv(a):
        return pow(a % p, -1, p)

    def ev(a, x):
        return reduce(lambda acc, b: (acc*x+b) % p, reversed(a), 0)

    def sc(a, s):
        return norm([s*v for v in a])

    def add(a, b):
        c = [0] * max(len(a), len(b))
        for i, v in enumerate(a):
            c[i] += v
        for i, v in enumerate(b):
            c[i] += v
        return norm(c)

    def sub(a, b):
        return add(a, sc(b, -1))

    def mul(a, b):
        if not a or not b:
            return []
        c = [0] * (len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return norm(c)

    def prod(items):
        return reduce(mul, items, [1])

    def rem(a, b):
        a = a[:]
        ib = inv(b[-1])
        while len(a) >= len(b):
            d = len(a)-len(b)
            u = a[-1]*ib % p
            for i, v in enumerate(b):
                a[d+i] -= u*v
            a = norm(a)
        return a

    def solve_or_det(rows, rhs=None):
        n = len(rows)
        rows = [[v % p for v in row] for row in rows]
        if rhs is not None:
            rows = [row+[b % p] for row, b in zip(rows, rhs)]
        determinant = 1
        for j in range(n):
            k = next((k for k in range(j, n) if rows[k][j]), None)
            if k is None:
                assert rhs is None
                return 0
            if k != j:
                rows[k], rows[j] = rows[j], rows[k]
                determinant = -determinant
            determinant = determinant * rows[j][j] % p
            rows[j] = [x*inv(rows[j][j]) % p for x in rows[j]]
            for i in range(n):
                if i != j:
                    c = rows[i][j]
                    rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[j])]
        return determinant % p if rhs is None else [r[-1] for r in rows]

    def coprime(a, b):
        if not direct:
            while b:
                a, b = b, rem(a, b)
            return len(a) == 1
        n = len(a)-1
        cols = [rem([0]*j+b, a) for j in range(n)]
        rows = [[c[i] if i < len(c) else 0 for c in cols] for i in range(n)]
        return solve_or_det(rows) != 0

    def coeffdet(rows):
        if len(rows) == 1:
            return rows[0][0]
        terms = (
            sc(mul(a, coeffdet([r[:i]+r[i+1:] for r in rows[1:]])), (-1)**i)
            for i, a in enumerate(rows[0]) if a
        )
        return reduce(add, terms, [])

    def determinant(rows, degree):
        if not direct:
            result = coeffdet(rows)
        else:
            xs = range(degree+1)
            vals = [solve_or_det([[ev(a, x) for a in row] for row in rows]) for x in xs]
            result = norm(solve_or_det([[pow(x, k, p) for k in xs] for x in xs], vals))
            assert ev(result, degree+1) == solve_or_det(
                [[ev(a, degree+1) for a in row] for row in rows]
            )
        assert len(result) <= degree+1
        return result

    def primitive(f, x):
        if not direct:
            return sum(a*pow(x, j+1, p)*inv(j+1) for j, a in enumerate(f)) % p
        return x*ev([a*inv(j+1) % p for j, a in enumerate(f)], x) % p

    def affine(a, u, y1, y2, d):
        return sc(add(sc(y1, u-d), sc(y2, d-a)), inv(u-a))

    leg = [(-1)**(7+j)*comb(7, j)*comb(7+j, j) for j in range(8)]
    assert leg[-1] % p
    nodes = tuple(r for r in range(p) if ev(leg, r) == 0)
    assert len(nodes) == 7 and 0 not in nodes and 1 not in nodes
    monic = sc(leg, inv(leg[-1]))
    assert monic == prod([[-r, 1] for r in nodes])
    v = {r: inv(primitive(prod([[-s, 1] for s in nodes if s != r]), 1)) for r in nodes}
    triples = fourth = fifth = reduced_constant = reduced_linear = 0
    for a, t, u in permutations(nodes, 3):
        G = prod([[0, 1], [-a, 1], [-t, 1], [-u, 1]])
        ell0, ell1, ell2 = [primitive([0]*j+G, t) for j in range(3)]
        assert ell0
        phi = mul(G, [-ell1, ell0])
        psi = mul(G, [-ell2, 0, ell0])
        assert len(phi) == 6 and len(psi) == 7
        assert primitive(phi, t) == primitive(psi, t) == 0
        # Coefficients of the constant and z parts of p0 in x, ..., x^6.
        mat = [[pow(r, j, p) for j in range(1, 7)] for r in (a, t, u)]
        mat += [[pow(r, j+1, p)*inv(j+1) % p for j in range(1, 7)] for r in (a, t, u)]
        if not direct:
            p00 = [0]+solve_or_det(mat, [-1, 0, 0, 0, 0, 0])
            p01 = [0]+solve_or_det(mat, [0, 0, -1, 0, 0, 0])
        else:
            # Primitive = x^2(x-a)(x-t)(x-u) times a degree-two interpolant.
            base = prod([[0, 0, 1], [-a, 1], [-t, 1], [-u, 1]])
            def derivative_from_one_target(r):
                den = r*r
                for s in (a, t, u):
                    if s != r:
                        den *= (r-s)*(r-s)
                primitive_poly = sc(mul(base, prod([[-s, 1] for s in (a, t, u) if s != r])), -inv(den))
                return [(j*w) % p for j, w in enumerate(primitive_poly) if j]
            p00, p01 = derivative_from_one_target(a), derivative_from_one_target(u)
        for r in (a, t, u):
            assert ev(p00, r) == int(r == a)*(-1) % p
            assert ev(p01, r) == int(r == u)*(-1) % p
            assert primitive(p00, r) == primitive(p01, r) == 0
        triples += 1
        for d in nodes:
            if d in (a, t, u):
                continue
            F, H = ev(phi, d), ev(psi, d)
            I, L = primitive(phi, d), primitive(psi, d)
            N = (F*L-H*I) % p
            assert F and N
            U = affine(a, u, [0, primitive(phi, a)], [primitive(phi, u)], d)
            V = affine(a, u, [0, primitive(psi, a)], [primitive(psi, u)], d)
            D = sub(sc(V, F), sc(U, H))
            X = sub(sc(V, I), sc(U, L))
            Y = add(mul([ev(p00, d), ev(p01, d)], D), [0, N])
            R4 = sub(mul(X, Y), prod([[primitive(p00, d), primitive(p01, d)], D, D]))
            assert D and len(R4) == 4
            fourth += 1
            for e in nodes:
                if e in (a, t, u, d):
                    continue
                labels = (a, t, u, d, e)
                P = prod([[0, 1]]+[[-r, 1] for r in labels])
                dets = []
                for probe in (P, [0]+P):
                    Ia, It, Iu, Id, Ie = [primitive(probe, r) for r in labels]
                    rows = [
                        [[1], [a], [a*a], [v[a]], [Ia]],
                        [[], [], [], [v[t]], [It]],
                        [[0, 1], [0, u], [0, u*u], [v[u]], [Iu]],
                        [[0, N], [0, d*N], [0, d*d*N], sc(D, v[d]), sc(D, Id)],
                    ]
                    A = determinant(rows+[[[1], [e], [e*e], [], []]], 2)
                    B = determinant(rows+[[[], [], [], [v[e]], [Ie]]], 2)
                    assert (not A or A[0] == 0) and (not B or B[:2] == [0, 0])
                    dets.append((A, B))
                elim = sub(mul(dets[0][0], dets[1][1]), mul(dets[1][0], dets[0][1]))
                assert len(elim) in (4, 5) and elim[:3] == [0, 0, 0]
                reduced = elim[3:]
                assert coprime(R4, reduced), (p, labels, R4, reduced)
                reduced_constant += int(len(reduced) == 1)
                reduced_linear += int(len(reduced) == 2)
                fifth += 1
    assert (triples, fourth, fifth) == (210, 840, 2520)
    print(f"{p}: roots {','.join(map(str, nodes))}; {triples} triple calibrations; "
          f"{fourth} nonzero fourth guards and full-degree cubics; "
          f"{fifth} fifth roles coprime ({reduced_constant} constant, {reduced_linear} linear).")


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["direct"])
    for prime in (3877, 6709):
        verify(prime, bool(sys.argv[1:]))
