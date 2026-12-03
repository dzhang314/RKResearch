#!/usr/bin/env python3
"""Exact weight-X quintic left-port obstruction."""
from itertools import combinations

from flint import (
    fmpq_poly,
    fq_default_ctx,
    fq_default_poly_ctx,
    nmod_mat,
    nmod_poly,
)


def jacobi(n):
    x = fmpq_poly([0, 1])
    f = x ** (n + 1) * (1 - x) ** n
    for _ in range(n):
        f = f.derivative()
    f, rem = divmod(f, x)
    assert rem.is_zero()
    f /= f[n]
    assert all((x ** (j + 1) * f).integral()(1) == 0 for j in range(n))
    return f


A, B = jacobi(7), jacobi(8)
PAIRS = list(combinations(range(7), 2))


def reduce(poly, p):
    return nmod_poly([
        int(c.numerator) * pow(int(c.denominator), -1, p) % p for c in poly
    ], p)


def quartic_drop():
    p = 1009
    field = fq_default_ctx(p, 4, "w")
    algebra = fq_default_poly_ctx(field)
    x, zero = algebra.gen(), field(0)
    f = algebra([int(c) for c in reduce(A, p)])
    roots = [r for r, mult in f.roots() if mult == 1]
    assert len(set(roots)) == 7 and all(r != zero for r in roots)
    count = 0
    for u in roots:
        for a, z in combinations([r for r in roots if r != u], 2):
            q, rem = divmod(f, (x - u) * (x - a) * (x - z))
            assert rem.is_zero()
            first = algebra([zero] + [
                c * field(pow(j + 1, -1, p)) for j, c in enumerate(x * q)
            ])
            assert first(u) != zero
            count += 1
    assert count == 105
    print("degree-drop fixed Jacobi7: 105 nonzero left primitives at 1009")


def quintic(p):
    aa, bb = reduce(A, p), reduce(B, p)
    assert aa.degree() == 7 and bb.degree() == 8
    assert aa.gcd(aa.derivative()).is_one() and aa.gcd(bb).is_one()
    zero = nmod_mat(21, 21, [0] * 441, p)
    identity = nmod_mat(21, 21, [int(i == j) for i in range(21) for j in range(21)], p)

    def values(u):
        au, bu = int(aa(u)), int(bb(u))
        assert au != 0
        w, rem = divmod(bb * au - aa * bu, nmod_poly([-u, 1], p))
        assert rem.is_zero() and int(w[7]) == au
        inv = pow(au, -1, p)
        c = [[0] * 7 for _ in range(7)]
        for j in range(6):
            c[j + 1][j] = 1
        for j in range(7):
            c[j][6] = -int(w[j]) * inv % p
        add = nmod_mat(21, 21, [
            c[i][k] * (j == ell) + (i == k) * c[j][ell]
            - c[j][k] * (i == ell) - (j == k) * c[i][ell]
            for i, j in PAIRS for k, ell in PAIRS
        ], p)
        prod = nmod_mat(21, 21, [
            c[i][k] * c[j][ell] - c[i][ell] * c[j][k]
            for i, j in PAIRS for k, ell in PAIRS
        ], p)
        q = [zero] * 8
        for j in range(7, 1, -1):
            q[j - 2] = identity * int(w[j]) + add * q[j - 1] - prod * q[j]
        result = []
        for k in (1, 2):
            matrix = zero
            for j in range(6):
                matrix = matrix + q[j] * (pow(u, j, p) * pow(j + k + 1, -1, p) % p)
            result.append(int(matrix.det()) * pow(au, -6, p) % p)
        return result

    polys = [nmod_poly([], p), nmod_poly([], p)]
    interpolation_basis = nmod_poly([1], p)
    points = [u for u in range(p) if aa(u) != 0]
    assert len(points) >= 219
    for u in points[:211]:
        v = values(u)
        inverse = pow(int(interpolation_basis(u)), -1, p)
        for j in range(2):
            polys[j] += interpolation_basis * ((v[j] - int(polys[j](u))) * inverse % p)
        interpolation_basis *= nmod_poly([-u, 1], p)
    assert [f.degree() for f in polys] == [210, 210]
    leads = [int(f[210]) for f in polys]
    assert leads == [pow(7, -21, p), pow(8, -21, p)]
    for u in points[211:219]:
        assert [int(f(u)) for f in polys] == values(u)
    assert polys[0].gcd(polys[1]).is_one()
    print(f"quintic mod {p}: degree (210,210), leads {leads}, gcd 1, 8 rechecks")


def main():
    quartic_drop()
    quintic(1009)
    quintic(1033)


if __name__ == "__main__":
    main()
