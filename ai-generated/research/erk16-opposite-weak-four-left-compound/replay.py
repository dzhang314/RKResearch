#!/usr/bin/env python3
"""Exact compound norms for reflected weak-four and a cubic comparison."""

from itertools import combinations
from math import comb

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import numpy as np
import sympy as sp


def reflect(a):
    return tuple((-1) ** i * sum(comb(j, i) * a[j] for j in range(i, len(a)))
                 for i in range(len(a)))


CASES = (
    ("opposite weak-four", 4, 1,
     reflect((-8, 252, -2520, 11550, -27720, 36036, -24024, 6435)),
     reflect((0, -36, 840, -6930, 27720, -60060, 72072, -45045, 11440)),
     2**21 * 5**6 * 7**7 * 11**5 * 13**3,
     ((1009, 204), (1013, 211), (103, 69))),
    ("one-sided weak-five cubic", 3, 2,
     (1, -27, 225, -825, 1485, -1287, 429),
     (-1, 35, -385, 1925, -5005, 7007, -5005, 1430),
     2**6 * 5**5 * 11**4 * 13**2,
     ((1009, 666), (103, 54))),
)


def wedge_coefficients(n, k):
    basis = list(combinations(range(n), k))
    lookup = {b: i for i, b in enumerate(basis)}
    cleared = [i for i, b in enumerate(basis) if n - 1 in b]
    matrices = np.zeros((2, n + 1, len(basis), len(basis)), dtype=np.int64)
    for j in range(2):
        for col, b in enumerate(basis):
            for count in range(k + 1):
                m = k + 2 + j - count
                assert 420 % m == 0
                coefficient = (-1)**count * (420 // m)
                for selected in combinations(range(k), count):
                    use_last = n - 1 in b and b.index(n - 1) in selected
                    for t in range(n) if use_last else (None,):
                        chosen = tuple((t if q == n - 1 else q + 1) if a in selected else q
                                       for a, q in enumerate(b))
                        if len(set(chosen)) != k:
                            continue
                        sign = (-1)**sum(chosen[i] > chosen[j]
                                         for i in range(k) for j in range(i + 1, k))
                        row = lookup[tuple(sorted(chosen))]
                        matrices[j, 0 if t is None else t + 1, row, col] += (
                            sign * coefficient * (1 if t is None else -1)
                        )
    assert len(cleared) == comb(n - 1, k - 1)
    return cleared, len(basis), matrices


def run_prime(prime, J, S, k, cleared, size, matrices):
    p = prime
    nonsquare = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
    n = len(J) - 1
    degree = 2 * n * len(cleared)
    zero, one = (0, 0), (1, 0)

    def add(a, b):
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(a, b):
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def mul(a, b):
        return ((a[0] * b[0] + nonsquare * a[1] * b[1]) % p,
                (a[0] * b[1] + a[1] * b[0]) % p)

    def inverse(a):
        norm = (a[0] * a[0] - nonsquare * a[1] * a[1]) % p
        assert norm != 0
        scalar = pow(norm, -1, p)
        return (a[0] * scalar % p, -a[1] * scalar % p)

    def evaluate(f, a):
        value = zero
        for coef in reversed(f):
            value = add(mul(a, value), coef)
        return value

    def det(real, imag):
        real = real.copy() % p
        imag = imag.copy() % p
        product = one
        for j in range(len(real)):
            indices = np.flatnonzero((real[j:, j] != 0) | (imag[j:, j] != 0))
            if not len(indices):
                return zero
            i = j + int(indices[0])
            if i != j:
                real[[j, i]] = real[[i, j]]
                imag[[j, i]] = imag[[i, j]]
                product = sub(zero, product)
            pivot = int(real[j, j]), int(imag[j, j])
            product = mul(product, pivot)
            a, b = inverse(pivot)
            ratios_real = ((real[j + 1:, j] * a + nonsquare * imag[j + 1:, j] * b)
                           % p)[:, None]
            ratios_imag = ((real[j + 1:, j] * b + imag[j + 1:, j] * a) % p)[:, None]
            row_real = real[j, j + 1:][None, :]
            row_imag = imag[j, j + 1:][None, :]
            real[j + 1:, j + 1:] = (
                real[j + 1:, j + 1:] - ratios_real * row_real
                - nonsquare * ratios_imag * row_imag
            ) % p
            imag[j + 1:, j + 1:] = (
                imag[j + 1:, j + 1:] - ratios_real * row_imag - ratios_imag * row_real
            ) % p
        return product

    def sample(a):
        ja = evaluate([(j % p, 0) for j in J], a)
        sa = evaluate([(s % p, 0) for s in S], a)
        numerator = [sub(mul(ja, (s % p, 0)), mul(sa, (j % p, 0)))
                     for j, s in zip((*J, 0), S)]
        quotient = [zero] * (n + 1)
        quotient[n] = numerator[n + 1]
        for i in range(n - 1, -1, -1):
            quotient[i] = add(numerator[i + 1], mul(a, quotient[i + 1]))
        assert add(numerator[0], mul(a, quotient[0])) == zero
        v, power = [], one
        for coef in quotient:
            v.append(mul(coef, power))
            power = mul(power, a)
        results = []
        for j in range(2):
            real = matrices[j, 0].copy()
            imag = np.zeros_like(real)
            imag[:, cleared] = real[:, cleared] * v[n][1]
            real[:, cleared] *= v[n][0]
            for i in range(n):
                real += v[i][0] * matrices[j, i + 1]
                imag += v[i][1] * matrices[j, i + 1]
            results.append(det(real, imag))
        return results

    def interpolate(nodes, values):
        dd = list(values)
        basis = [one]
        result = [zero] * len(nodes)
        for k, a in enumerate(nodes):
            for j, v in enumerate(basis):
                result[j] = add(result[j], mul(dd[0], v))
            shifted = [zero] * (len(basis) + 1)
            for j, v in enumerate(basis):
                shifted[j] = sub(shifted[j], mul(a, v))
                shifted[j + 1] = add(shifted[j + 1], v)
            basis = shifted
            dd = [mul(sub(dd[j + 1], dd[j]), inverse(sub(nodes[j + k + 1], nodes[j])))
                  for j in range(len(dd) - 1)]
        return result

    assert degree + 1 < p * p
    nodes = [(i % p, i // p) for i in range(degree + 1)]
    values = list(zip(*(sample(a) for a in nodes)))
    field = fmpz_mod_poly_ctx(p)
    polynomials = []
    for j, column in enumerate(values):
        f = interpolate(nodes, column)
        expected = pow(J[-1] * S[-1], len(cleared), p) * pow(420 // (k + 2 + j), size, p) % p
        assert expected != 0 and f[-1] == (expected, 0)
        assert all(b == 0 for a, b in f)
        further_node = (p - 1, degree // p + 1)
        assert further_node not in nodes
        assert evaluate(f, further_node) == sample(further_node)[j]
        polynomials.append(field([a for a, b in f]))
    a, b = polynomials
    assert a.degree() == b.degree() == degree
    return degree, int(a.leading_coefficient()), int(b.leading_coefficient()), int(a.resultant(b))


def check_opposite_cubic():
    p = 103
    field = fq_default_ctx(p, 12, "z")
    polynomials = fq_default_poly_ctx(field)
    x = polynomials.gen()
    zero, one = field(0), field(1)
    J = polynomials([field(a % p) for a in CASES[0][3]])
    roots = [a for a, e in J.roots() if e == 1]
    assert len(roots) == len(set(roots)) == 7
    assert zero not in roots and one not in roots
    iv = [zero] + [field(pow(i, -1, p)) for i in range(1, 7)]
    count = 0
    for subset in combinations(roots, 3):
        q = polynomials(1)
        for a in subset:
            q *= x - a
        for a in roots:
            if a in subset:
                continue
            tests = [sum((q[i] * a**(i+j+2) * iv[i+j+2]
                          for i in range(4)), zero) for j in (0, 1)]
            assert any(t != zero for t in tests), (subset, a)
            count += 1
    assert count == 140
    print("opposite weak-four cubic split degree 12; nonzero local pairs:", count)


def main():
    check_opposite_cubic()
    x = sp.Symbol("X")
    for name, k, weight, J, S, pencil_resultant, primes in CASES:
        n = len(J) - 1
        for row in (J, S):
            for k0 in range(n):
                if weight == 1:
                    moment = sum(sp.Rational(a, (i + k0 + 1) * (i + k0 + 2))
                                 for i, a in enumerate(row))
                else:
                    moment = sum(sp.Rational(a, (i + k0 + 2) * (i + k0 + 3))
                                 for i, a in enumerate(row))
                assert moment == 0
        assert abs(int(sp.resultant(sum(a*x**i for i, a in enumerate(J)),
                                    sum(a*x**i for i, a in enumerate(S)), x))) == pencil_resultant
        cleared, size, matrices = wedge_coefficients(n, k)
        for prime, expected in primes:
            result = run_prime(prime, J, S, k, cleared, size, matrices)
            print(name, "prime", prime, "degree", result[0],
                  "leading", result[1], result[2], "resultant", result[3], flush=True)
            if expected is not None:
                assert result[3] == expected != 0


if __name__ == "__main__":
    main()
