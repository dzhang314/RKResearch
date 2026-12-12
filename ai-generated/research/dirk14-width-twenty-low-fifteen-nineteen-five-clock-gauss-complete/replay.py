#!/usr/bin/env python3
"""Exact fixed Gaussian roles, including a degree-13 Macaulay replay."""
from functools import reduce
from itertools import combinations
from math import comb, isqrt
import sys

from sympy import GF
from sympy.polys.groebnertools import groebner
from sympy.polys.rings import ring


def degree(f):
    return max((sum(m) for m in f), default=-1)


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * b * determinant([r[:j]+r[j+1:] for r in a[1:]])
               for j, b in enumerate(a[0]) if b)


def cross(a, b):
    return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def verify(p, direct):
    assert p > 13 and all(p % i for i in range(2, isqrt(p)+1))

    def inv(a):
        return pow(int(a) % p, -1, p)

    def value(a, x):
        return reduce(lambda c, q: (c*x+q) % p, reversed(a), 0)

    def scale(a, b):
        return [z*b % p for z in a]

    def mul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return [x % p for x in c]

    def prod(xs):
        return reduce(mul, xs, [1])

    def primitive(f, x):
        if direct:
            return x*value([v*inv(i+1) % p for i, v in enumerate(f)], x) % p
        return sum(v*pow(x, i+1, p)*inv(i+1) for i, v in enumerate(f)) % p

    def derivative(f):
        return [i*v % p for i, v in enumerate(f) if i]

    def solve(a, b):
        a = [[v % p for v in r]+[q % p] for r, q in zip(a, b)]
        for j in range(len(a)):
            k = next(k for k in range(j, len(a)) if a[k][j])
            a[j], a[k] = a[k], a[j]
            a[j] = scale(a[j], inv(a[j][j]))
            for i in range(len(a)):
                if i != j:
                    a[i] = [(v-a[i][j]*w) % p for v, w in zip(a[i], a[j])]
        return [r[-1] for r in a]

    def bases(first):
        if direct:
            scalar, marked = [], []
            for r in first:
                others = [s for s in (0, *first) if s != r]
                l = prod([scale([-s, 1], inv(r-s)) for s in others])
                l2 = mul(l, l)
                w = 2*value(derivative(l), r)
                scalar.append(derivative(mul([1+w*r, -w], l2)))
                marked.append(derivative(mul([r, -1], l2)))
        else:
            G = prod([[0, 1]]+[[-r, 1] for r in first])
            mat = [[primitive([0]*j+G, r) for j in range(3)] for r in first]
            scalar = [mul(G, solve(mat, [int(i == j) for j in range(3)]))
                      for i in range(3)]
            mat = [[pow(r, j, p) for j in range(1, 7)] for r in first]
            mat += [[pow(r, j+1, p)*inv(j+1) for j in range(1, 7)] for r in first]
            marked = [[0]+solve(mat, [-int(i == j) for j in range(6)]) for i in range(3)]
        for i, (f, g) in enumerate(zip(scalar, marked)):
            assert f[0] == g[0] == 0
            for j, r in enumerate(first):
                assert value(f, r) == primitive(g, r) == 0
                assert primitive(f, r) == int(i == j)
                assert value(g, r) == (-int(i == j)) % p
        return scalar, marked

    def determinants(first_four_h, clocks, integrals, v):
        ans = []
        e = clocks[-1]
        for J in integrals:
            rows = [[h, h*r, h*r*r, v[r], j]
                    for h, r, j in zip(first_four_h, clocks[:4], J[:4])]
            T = determinant(rows+[[1, e, e*e, 0, 0]])
            B = determinant(rows+[[0, 0, 0, v[e], J[-1]]])
            ans.append((T, B))
        return ans

    def eliminant(ds):
        (T0, B0), (T1, B1) = ds
        return T0*B1-T1*B0

    R, x, y = ring("x,y", GF(p), order="grevlex")
    S, z = ring("z", GF(p))

    def coprime(f, g):
        assert degree(f) == 2
        if not direct:
            return degree(f.gcd(g)) == 0
        cols = [(z**j*g) % f for j in range(2)]
        return determinant([[int(col.get((i,), 0)) for col in cols]
                            for i in range(2)]) % p != 0

    def excludes(fs):
        if not direct:
            return groebner(fs, R, method="buchberger") == [R.one]
        from flint import nmod_mat
        cap = 13
        cols = [(i, n-i) for n in range(cap, -1, -1) for i in range(n, -1, -1)]
        position = {m: j for j, m in enumerate(cols)}
        rows = []
        for f in fs:
            if not f:
                continue
            terms = [(i, j, int(c)) for (i, j), c in f.items()]
            for n in range(cap-degree(f)+1):
                for k in range(n+1):
                    row = [0]*len(cols)
                    for i, j, c in terms:
                        row[position[(i+k, j+n-k)]] = c
                    rows.append(row)
        reduced, rank = nmod_mat(rows, p).rref()
        return (rank > 0 and reduced[rank-1, len(cols)-1] == 1
                and all(not reduced[rank-1, i] for i in range(len(cols)-1)))

    leg = [(-1)**(7+j)*comb(7, j)*comb(7+j, j) for j in range(8)]
    assert leg[-1] % p
    nodes = tuple(r for r in range(p) if value(leg, r) == 0)
    assert len(nodes) == 7 and 0 not in nodes and 1 not in nodes
    assert scale(leg, inv(leg[-1])) == prod([[-r, 1] for r in nodes])
    v = {r: inv(primitive(prod([[-s, 1] for s in nodes if s != r]), 1)) for r in nodes}

    nfirst = nfourth = nfifth = ncompletion = 0
    for first in combinations(nodes, 3):
        phi_basis, p0_basis = bases(first)
        nfirst += 1
        for d in nodes:
            if d in first:
                continue
            chi_coeff = [r-d for r in first]
            Frow = [value(f, d) for f in phi_basis]
            Arow = [primitive(f, d) for f in phi_basis]
            Lrow = [q*v % p for q, v in zip(chi_coeff, Frow)]
            Irow = [q*v % p for q, v in zip(chi_coeff, Arow)]
            Prow = [value(f, d) for f in p0_basis]
            Jrow = [primitive(f, d) for f in p0_basis]
            singular = [u % p for u in cross(Lrow, Irow)]
            assert all(singular)
            singular = [u*inv(singular[0]) % p for u in singular]
            infinite = [u % p for u in cross(Frow, Lrow)]
            assert any(infinite)
            limit_h4 = -dot(infinite, Prow) % p
            f4, j4 = dot(singular, Frow), dot(singular, Arow)
            singular_q = (j4-z)*(dot(singular, Prow)+z)-dot(singular, Jrow)*f4
            assert degree(singular_q) == 2
            k = next(k for k, v in enumerate(Lrow) if v)
            i, j = [j for j in range(3) if j != k]

            def affine_head(ring, a, b):
                h = [None]*3
                h[i], h[j] = a, b
                h[k] = (1-Lrow[i]*a-Lrow[j]*b)*inv(Lrow[k])
                return [ring(v) for v in h]

            def fourth(h):
                F = dot(h, Frow)
                I = dot(h, Irow)
                H = dot(h, Arow)-I*F
                Y = dot(h, Prow)+H
                return F, H, Y, I*Y-dot(h, Jrow)

            nfourth += 1
            for e in nodes:
                if e in (*first, d):
                    continue
                clocks = (*first, d, e)
                P = prod([[0, 1]]+[[-r, 1] for r in clocks])
                integrals = [[primitive(q, r) for r in clocks] for q in (P, [0]+P)]

                # Either the fourth diagonal is nonintegral or the fourth L vanishes.
                inf_res = eliminant(determinants(infinite+[limit_h4], clocks, integrals, v))
                assert inf_res % p, (p, clocks, "infinite diagonal")
                sing_res = eliminant(determinants(singular+[z], clocks, integrals, v))
                assert degree(sing_res) <= 2 and coprime(singular_q, sing_res), (p, clocks, "L=0")

                # An intervening completion fixes F=1/(r-d), leaving one variable.
                for r in (0, *first):
                    target = inv(r-d)-Frow[k]*inv(Lrow[k])
                    a = (Frow[i]-Frow[k]*Lrow[i]*inv(Lrow[k])) % p
                    b = (Frow[j]-Frow[k]*Lrow[j]*inv(Lrow[k])) % p
                    assert a or b
                    h = affine_head(S, z, (target-a*z)*inv(b)) if b else affine_head(S, target*inv(a), z)
                    F, H, _, R4 = fourth(h)
                    assert F == inv(r-d) and degree(H) <= 1 and degree(R4) == 2
                    R5 = eliminant(determinants(h+[H], clocks, integrals, v))
                    assert degree(R5) <= 5 and coprime(R4, R5), (p, clocks, r, "completion")
                    ncompletion += 1

                # No completion: true fifth marked and scalar equations apply.
                h = affine_head(R, x, y)
                F, H, Y, R4 = fourth(h)
                ds = determinants(h+[H], clocks, integrals, v)
                R5 = eliminant(ds)
                f = [value(q, e) for q in phi_basis]
                Jf = [primitive(q, e) for q in phi_basis]
                chi = dot(h, [q*v for q, v in zip(chi_coeff, f)])
                Jchi = dot(h, [q*v for q, v in zip(chi_coeff, Jf)])
                Xi, JXi = dot(h, f)-F*chi, dot(h, Jf)-F*Jchi
                W = 1-F*(e-d)
                M = dot(h, [value(q, e) for q in p0_basis])-Y*chi
                JM = dot(h, [primitive(q, e) for q in p0_basis])-Y*Jchi
                C0 = JXi*M-Xi*JM
                C1 = JXi-W*M-Xi*Y*(e-d)
                C2 = -W
                E = [C0*T*T-C1*T*B+C2*B*B for T, B in ds]
                assert degree(R4) <= 3 and degree(R5) <= 7
                assert all(degree(g) <= 11 for g in E)
                assert excludes([R4, R5, *E]), (p, clocks, "marked")
                nfifth += 1
    assert (nfirst, nfourth, nfifth, ncompletion) == (35, 140, 420, 1680)
    print(f"{p}: roots {','.join(map(str, nodes))}; {nfirst} prefix bases; {nfourth} fourth roles.")
    print(f"{nfifth} diagonal-pole exclusions; {nfifth} singular-cut exclusions; "
          f"{ncompletion} completion exclusions; {nfifth} marked unit-ideal certificates.")


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["direct"])
    for prime in (6709, 7349):
        verify(prime, bool(sys.argv[1:]))
