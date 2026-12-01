#!/usr/bin/env python3
"""Exact sparse-integer integration and determinant replay; no third-party modules."""
from itertools import permutations

ZERO = (0, 0, 0, 0)
X = {(1, 0, 0, 0): 1}
Y = {(0, 1, 0, 0): 1}
Z = {(0, 0, 1, 0): 1}
T = {(0, 0, 0, 1): 1}


def add(*polynomials):
    out = {}
    for p in polynomials:
        for deg, coeff in p.items():
            out[deg] = out.get(deg, 0) + coeff
    return {k: v for k, v in out.items() if v}


def scale(c, p):
    return {k: c * v for k, v in p.items() if c * v}


def mul(*polynomials):
    out = {ZERO: 1}
    for p in polynomials:
        acc = {}
        for a, x in out.items():
            for b, y in p.items():
                d = tuple(u + v for u, v in zip(a, b, strict=True))
                acc[d] = acc.get(d, 0) + x * y
        out = {k: v for k, v in acc.items() if v}
    return out


def power(p, n):
    return mul(*([p] * n))


def cleared_integral(p, denominator_scale):
    out = {}
    for (i, j, k, n), a in p.items():
        q, r = divmod(denominator_scale * a, n + 1)
        assert not r
        out[i, j, k, n + 1] = q
    return out


def insert_clock(p, which):
    acc = {}
    for deg, coeff in p.items():
        d = list(deg)
        d[which] += d[3]
        d[3] = 0
        k = tuple(d)
        acc[k] = acc.get(k, 0) + coeff
    return {k: v for k, v in acc.items() if v}


def parity(p):
    return (-1) ** sum(a > b for i, a in enumerate(p) for b in p[i + 1 :])


def main():
    primitive_columns = [
        cleared_integral(mul(power(T, k + 1), add(T, scale(-1, X)), add(T, scale(-1, Y))), den)
        for k, den in enumerate((12, 60, 60))
    ]
    matrix = [[insert_clock(p, j) for p in primitive_columns] for j in range(3)]
    det = add(*(scale(parity(p), mul(*(matrix[i][p[i]] for i in range(3))))
                for p in permutations(range(3))))
    factored = scale(60, mul(power(X, 3), power(Y, 3), power(Z, 2),
                 power(add(X, scale(-1, Y)), 3), power(add(X, scale(-1, Z)), 2),
                 power(add(Y, scale(-1, Z)), 2)))
    assert det == factored
    assert all(sum(d) == 15 and d[3] == 0 and max(d) < 16 for d in det)
    assert len({d[0] * 256 + d[1] * 16 + d[2] for d in det}) == len(det)
    print(f"exact donor determinant: {len(det)} nonzero coefficients, homogeneous degree 15")


if __name__ == "__main__":
    main()
