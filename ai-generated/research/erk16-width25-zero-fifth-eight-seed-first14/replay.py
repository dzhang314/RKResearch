#!/usr/bin/env python3
"""Exact fixed-grid veto for three early internal silent providers."""

from collections import Counter
from itertools import permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

P = 103


def main():
    X = fmpq_poly([0, 1])
    weight = X * (1 - X)
    numerator = weight**8
    for _ in range(7):
        numerator = numerator.derivative()
    jac, rem = divmod(numerator, weight)
    assert rem.is_zero() and jac.degree() == 7
    jac /= jac[7]
    assert all((weight * jac * X**j).integral()(1) == 0 for j in range(7))
    assert jac(1 - X) == -jac
    mod_jac = nmod_poly([
        int(a.numerator) * pow(int(a.denominator), -1, P) % P
        for a in jac
    ], P)
    assert mod_jac(0) and mod_jac(1)
    assert mod_jac.gcd(mod_jac.derivative()).is_one()

    F = fq_default_ctx(P, 4, "w")
    K = fq_default_poly_ctx(F)
    x, zero = K.gen(), F(0)
    roots = [a for a, multiplicity in K([int(a) for a in mod_jac]).roots()
             if multiplicity == 1]
    assert len(roots) == len(set(roots)) == 7

    def integral(f, t=1):
        return K([zero] + [a * F(pow(i + 1, -1, P)) for i, a in enumerate(f)])(t)

    def determinant(matrix):
        if len(matrix) == 1:
            return matrix[0][0]
        return sum((
            (-1)**j * a * determinant([row[:j] + row[j + 1:] for row in matrix[1:]])
            for j, a in enumerate(matrix[0]) if a
        ), zero)

    def solve(matrix, rhs):
        d = determinant(matrix)
        assert d
        return [
            determinant([row[:j] + [b] + row[j + 1:] for row, b in zip(matrix, rhs)]) / d
            for j in range(len(matrix))
        ]

    cases = 0
    tap_checks = Counter()
    for u in roots:
        for clocks in permutations(roots, 3):
            r = [a / u for a in clocks]
            W = x
            for a in r:
                W *= x - a
            G = [[integral(W * x**(i + j)) for j in range(2)] for i in range(2)]
            V = x*x + K(solve(G, [-integral(W * x**(2+j)) for j in range(2)]))
            P0 = [K(solve(G, [integral(W * x**j, a) for j in range(2)])) for a in r]
            tests = []
            for i in range(3):
                f = x
                for j in range(3):
                    if j != i:
                        f *= x - r[j]
                tests.append(f)

            def R(j, i):
                return integral(P0[j] * tests[i]) - integral(tests[i], r[j])

            matrix, rhs = [], []
            for j, i in [(1, 1), (1, 2), (2, 2)]:
                a, b = P0[0](r[i]), P0[j](r[i])
                v, ell = V(r[i]), integral(V * tests[i])
                aR, bR = R(0, i), R(j, i)
                row = [zero] * 3
                row[0] = ell*b - bR*v
                row[j] = aR*v - ell*a
                matrix.append(row)
                rhs.append(-(aR*b - bR*a))
            z = solve(matrix, rhs)
            assert all(z)
            polys = [p0 + coeff*V for p0, coeff in zip(P0, z)]
            assert all(f.degree() == 2 for f in polys)
            assert all(polys[i].gcd(polys[j]).is_one()
                       for i, j in [(0, 1), (0, 2), (1, 2)])
            # A(F6) is one seed line, whereas A(F7 intersection H) has at
            # most the two seed lines w and Cw. The linearly weighted
            # coefficient divided by the top coefficient must be affine.
            assert determinant([[z[j], r[j]*z[j], polys[j][1]] for j in range(3)])
            for i in range(3):
                f = tests[i]
                ports = [polys[j](r[i])*f(r[i]) for j in range(i + 1)]
                residuals = [integral(polys[j] * f) - integral(f, r[j])
                             for j in range(i + 1)]
                assert all(a*d == b*c for a, b in zip(ports, residuals)
                           for c, d in zip(ports, residuals))
                if not any(ports):
                    tap_checks["unresolved"] += 1
                elif not any(residuals):
                    tap_checks["zero"] += 1
                else:
                    tap_checks["nonzero"] += 1
            cases += 1
    assert cases == 1470
    print("1470 geometric quadruples: unit moment and consistency matrices, three genuine quadratics, pairwise coprime")
    assert tap_checks == {"nonzero": 4410}
    print("4410 actual first-output internal provider taps recovered and nonzero")
    print("1470 actual first-advance affine-coefficient determinants nonzero")


if __name__ == "__main__":
    main()
