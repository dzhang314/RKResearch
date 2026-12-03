#!/usr/bin/env python3
"""Exact 5-provider degree-seven comparison for normalized eight-seed ERK16."""

from itertools import permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

P = 103


def main():
    X = fmpq_poly([0, 1])
    wt = X * (1 - X)
    numerator = wt**8
    for _ in range(7):
        numerator = numerator.derivative()
    jac, rem = divmod(numerator, wt)
    assert rem.is_zero() and jac.degree() == 7
    jac /= jac[7]
    assert jac(1 - X) == -jac
    assert all((wt * jac * X**j).integral()(1) == 0 for j in range(7))
    reduced = nmod_poly([
        int(a.numerator) * pow(int(a.denominator), -1, P) % P for a in jac
    ], P)
    assert reduced(0) != 0 and reduced(1) != 0
    assert reduced.gcd(reduced.derivative()).is_one()

    F = fq_default_ctx(P, 4, "w")
    K = fq_default_poly_ctx(F)
    x, zero, one = K.gen(), F(0), F(1)
    J = K([int(a) for a in reduced])
    roots = [a for a, multiplicity in J.roots() if multiplicity == 1]
    assert len(roots) == len(set(roots)) == 7
    assert all(a != zero and a != one for a in roots)

    def integral(f, t=1):
        return K([zero] + [a * F(pow(i + 1, -1, P)) for i, a in enumerate(f)])(t)

    def hull(nodes):
        result = K(1)
        for a in nodes:
            result *= x - a
        return result

    def rank(matrix, cols):
        rows = [list(row) for row in matrix]
        n = 0
        for j in range(cols):
            pivot = next((i for i in range(n, len(rows)) if rows[i][j] != 0), None)
            if pivot is None:
                continue
            rows[n], rows[pivot] = rows[pivot], rows[n]
            c = rows[n][j]
            rows[n] = [a / c for a in rows[n]]
            for i in range(n + 1, len(rows)):
                c = rows[i][j]
                if c != 0:
                    rows[i] = [a - c*b for a, b in zip(rows[i], rows[n])]
            n += 1
        return n

    full = [zero, one] + roots
    weights = {}
    for a in full:
        card = hull(k for k in full if k != a)
        assert card(a) != 0
        weights[a] = integral(card) / card(a)
        assert weights[a] != 0
    Lprime = (x * J).derivative()
    mass_slope = {a: weights[a] * Lprime(1 - a) for a in roots}
    assert all(b != 0 for b in mass_slope.values())

    shared = unshared = nonzero_ports = zero_ports = 0
    for u in roots:
        for clocks in permutations(roots, 5):
            r = [a / u for a in clocks]
            sigmas = [mass_slope[u] / mass_slope[a] for a in clocks]
            W = x * hull(r)
            tests = [W * x**j for j in range(2)]
            primitives = [[integral(f * x**k) for k in range(3)] for f in tests]
            assert primitives[0][0] != 0 or primitives[0][1] != 0

            # Coordinates are q00,q01,q02,q10,q11,q20,l6,l70,l71,
            # where Q(r,X)=q00+q01*r+q02*r^2+(q10+q11*r)*X+q20*X^2.
            matrix = []
            for a, sigma in zip(r, sigmas):
                B = [integral(f, a) - sigma*c[0] for f, c in zip(tests, primitives)]
                H = [[s, a*s, a*a*s, t, a*t, v, zero, zero, zero]
                     for s, t, v in primitives]
                H[0][6] = one
                H[1][6:] = [W[5], one, a]
                pivot = next((k for k, b in enumerate(B) if b != 0), None)
                assert (pivot is None) == (a == 1)
                if pivot is None:
                    matrix.extend(H)
                    zero_ports += 1
                else:
                    matrix.extend([
                        [B[pivot] * a - B[k] * b for a, b in zip(H[k], H[pivot])]
                        for k in range(2) if k != pivot
                    ])
                    nonzero_ports += 1
            assert rank(matrix, 9) == 5
            if u in clocks:
                shared += 1
            else:
                unshared += 1

    assert (shared, unshared) == (12600, 5040)
    assert (zero_ports, nonzero_ports) == (12600, 75600)
    print("17640 exact five-provider grids: every nine-coordinate comparison matrix has rank five")
    print("75600 nonzero actual B vectors; the 12600 zero B vectors are exactly shared output clocks")


if __name__ == "__main__":
    main()
