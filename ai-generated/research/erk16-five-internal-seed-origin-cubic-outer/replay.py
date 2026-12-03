#!/usr/bin/env python3
"""Exact four-outer/five-hull cubic certificate in Q and characteristic 103."""

from hashlib import sha256
from math import factorial, gcd

import sympy as sp


P = 103
u, v = sp.symbols("u v")
Q = sp.Rational
chosen = (
    ((0, 1, 2), (0, 1, 2, 3)),
    ((0, 1, 2), (0, 1, 2, 4)),
    ((0, 1, 3), (0, 1, 2, 3)),
)


def wunit(x):
    x = abs(int(x))
    assert x > 0
    while True:
        factor = gcd(x, factorial(16))
        if factor == 1:
            return x == 1
        x //= factor


def normalize(value, variables):
    denom, cleared = sp.Poly(value, *variables, domain=sp.QQ).clear_denoms(convert=True)
    assert wunit(denom) and int(denom) % P != 0
    content, primitive = cleared.primitive()
    assert int(content) % P != 0
    return int(denom), int(content), primitive


def signature(poly):
    values = ",".join(map(str, poly.all_coeffs())).encode("ascii")
    return sha256(values).hexdigest()


def moment(i):
    return Q(1, (i + 2) * (i + 3))


def main():
    M = sp.Matrix(
        [[u**i / Q(i + j + 2) for i in range(4)] for j in range(2)] +
        [[sum(sp.binomial(i + 1, k) * (-v)**k / Q(k + j + 2)
              for k in range(i + 2)) for i in range(4)] for j in range(2)]
    )
    determinant = sp.cancel(M.det() / (u * v))
    dd, dc, gate = normalize(determinant, (u, v))
    assert gate.degree(v) == 6
    print("outer determinant divided by uv: bidegree",
          gate.degree(u), gate.degree(v), "denominator", dd, "content", dc)

    weights = [[moment(i + j + 2) - (u + 1 - v) * moment(i + j + 1)
                + u * (1 - v) * moment(i + j) for i in range(4)]
               for j in range(9)]
    res = []
    for row_triple, hankel_rows in chosen:
        cofactors = [
            sp.cancel((-1)**i * M.extract(row_triple, [j for j in range(4) if j != i]).det() / u)
            for i in range(4)
        ]
        # A common u factor was removed; check the exact quotient is polynomial
        # and no integer denominator interferes with reduction at 103.
        for c in cofactors:
            for a in sp.Poly(c, u, v, domain=sp.QQ).coeffs():
                assert wunit(a.q) and int(a.q) % P != 0
        H = sp.Matrix([
            [sp.expand(sum(cofactors[k] * weights[i + j][k] for k in range(4)))
             for j in range(4)] for i in range(6)
        ])
        minor = H.extract(hankel_rows, range(4)).det(method="domain-ge")
        fd, fc, f = normalize(minor, (u, v))
        raw = sp.Poly(sp.resultant(gate.as_expr(), f.as_expr(), v), u, domain=sp.ZZ)
        c, retained = raw.primitive()
        assert int(c) % P != 0
        assert int(retained.LC()) % P != 0
        r103 = sp.Poly(retained.as_expr(), u, modulus=P)
        assert r103.degree() == retained.degree()
        print("cofactors", row_triple, "minor", hankel_rows, "degrees",
              f.degree(u), f.degree(v), "clear", fd, fc,
              "res-content-mod-103", int(c) % P,
              "res-degree", retained.degree(), "sha256", signature(retained))
        res.append(retained)

    assert [p.degree() for p in res] == [156, 156, 168]
    gcd_Q = sp.gcd(sp.gcd(res[0], res[1]), res[2])
    mod = [sp.Poly(f.as_expr(), u, modulus=P) for f in res]
    gcd_p = sp.gcd(sp.gcd(mod[0], mod[1]), mod[2])
    assert gcd_Q.is_one and gcd_p.is_one
    print("exact common resultant gcd over QQ:", gcd_Q.as_expr())
    print("exact common resultant gcd modulo 103:", gcd_p.as_expr())


if __name__ == "__main__":
    main()
