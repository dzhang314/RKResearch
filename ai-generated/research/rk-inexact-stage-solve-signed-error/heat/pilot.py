#!/usr/bin/env python3
"""Exact arithmetic pilot: inexact mass solves inside explicit Runge--Kutta steps.

Python >=3.9, standard library only. No downloads or filesystem writes.
Run: python3 -I -B -S pilot.py [--rows]
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt
import sys


M = ((4, 1, 0), (1, 4, 1), (0, 1, 4))
K = ((2, -1, 0), (-1, 2, -1), (0, -1, 2))
MINV = tuple(tuple(F(z, 56) for z in row)
             for row in ((15, -4, 1), (-4, 16, -4), (1, -4, 15)))
ZERO = (F(0),) * 3
METHODS = (
    ("RK4", ((), (F(1, 2),), (0, F(1, 2)), (0, 0, 1)), (F(1, 6), F(1, 3), F(1, 3), F(1, 6))),
    ("3/8", ((), (F(1, 3),), (F(-1, 3), 1), (1, -1, 1)), (F(1, 8), F(3, 8), F(3, 8), F(1, 8))),
)
STEPS = (F(1, 2), F(1), F(3, 2), F(2))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    check(len(x) == len(y), "dot shape")
    return sum(a * b for a, b in zip(x, y))


def matvec(B, y):
    return tuple(dot(row, y) for row in B)


def scale(a, x):
    return tuple(a * z for z in x)


def add(x, y):
    check(len(x) == len(y), "sum shape")
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return add(x, scale(-1, y))


def combine(row, vectors):
    check(len(row) == len(vectors), "stage shape")
    result = ZERO
    for a, v in zip(row, vectors):
        result = add(result, scale(a, v))
    return result


def sq(x):
    return dot(x, x)


def linear(y):
    return scale(-1, matvec(MINV, matvec(K, y)))


def step(y, h, A, b, mode):
    """Returns the one-step value and per-stage M^{-1} residuals."""
    slopes, errors = [], []
    for row in A:
        stage = add(y, scale(h, combine(row, slopes)))
        d = scale(-1, matvec(K, stage))
        if mode == "exact":
            k = matvec(MINV, d)
        elif mode == "jacobi":
            k = scale(F(1, 4), d)
        elif mode == "cg1":
            # Even when d=0, use both dot products and all matvecs, returning the exact zero.
            alpha = dot(d, d) / (dot(d, matvec(M, d)) or F(1))
            k = scale(alpha, d)
        else:
            raise ValueError("unknown solver")
        slopes.append(k)
        # The following audit does not count as solver work.
        r = sub(matvec(M, k), d)
        if mode == "cg1":
            check(dot(r, d) == 0, "one-step CG orthogonality")
        e = matvec(MINV, r)
        check(e == sub(k, linear(stage)), "mass residual identity")
        errors.append(e)
    return add(y, scale(h, combine(b, slopes))), errors


def transport(h, A, b, errors):
    """Separate direct residual and the three possible higher powers of hAF."""
    block, pieces = errors, []
    for _ in range(4):
        pieces.append(scale(h, combine(b, block)))
        block = [scale(h, linear(combine(row, block[:i]))) for i, row in enumerate(A)]
    check(all(x == ZERO for x in block), "nilpotence")
    return combine((1, 1, 1, 1), pieces), pieces


def flow(y, h):
    """Taylor center, degree-four value and conservative rational norm radius."""
    term = center = y
    for k in range(1, 37):
        term = scale(h / k, linear(term))
        center = add(center, term)
        if k == 4:
            Taylor4 = center
    radius = sum(map(abs, y)) * (F(4, 3) * h)**37 / factorial(37)
    return center, Taylor4, radius


def norm_upper(x):
    """Rational upper bound with an absolute gap at most 10^-24."""
    v, scale10 = sq(x), 10**24
    if not v:
        return F(0)
    return F(1 + isqrt(v.numerator * scale10**2 // v.denominator), scale10)


def class_rep(y):
    return max(y, y[::-1], scale(-1, y), scale(-1, y[::-1]))


def winner(gap, margin, identical):
    """0: RK4 wins; 1: 3/8 wins; 2: tie. gap is error^2(RK4)-error^2(3/8)."""
    if identical:
        check(gap == 0, "false tie")
        return 2
    check(abs(gap) > margin, "unresolved ranking")
    return int(gap > 0)


def main(rows=False):
    for i in range(3):
        e = tuple(F(i == j) for j in range(3))
        check(matvec(M, matvec(MINV, e)) == e, "wrong inverse")
    states = sorted({class_rep(y) for y in product(map(F, (-1, 0, 1)), repeat=3)} - {ZERO})
    check(len(states) == 9, "symmetry orbit count")
    print("Rational RK stages. One step. Euclidean errors. 9 initial states modulo sign/reversal.")
    print("Counts in the order (RK4 wins, 3/8 wins, ties); exact and Jacobi controls must tie.")
    n = 0
    max_radius = F(0)
    for h in STEPS:
        isolated_wins, total_wins = [0] * 3, [0] * 3
        for y in states:
            center, nominal, radius = flow(y, h)
            max_radius = max(max_radius, radius)
            tau = sub(nominal, center)
            state_rows, jacobi = [], []
            for name, A, b in METHODS:
                exact, exact_res = step(y, h, A, b, "exact")
                check(exact == nominal and all(z == ZERO for z in exact_res), "exact RK4 identity")
                jacobi.append(step(y, h, A, b, "jacobi")[0])
                approx, residuals = step(y, h, A, b, "cg1")
                delta, pieces = transport(h, A, b, residuals)
                check(delta == sub(approx, exact), "transport identity")
                total = sub(approx, center)
                cross = 2 * dot(tau, delta)
                check(sq(total) == sq(tau) + sq(delta) + cross, "cross term")
                state_rows.append((delta, total, cross))
                if rows or (h == 2 and y == (1, -1, 0)):
                    # Decimals are for display only. All comparisons below use exact fractions.
                    values = (norm_upper(tau), norm_upper(pieces[0]), norm_upper(sub(delta, pieces[0])),
                              norm_upper(delta), cross, norm_upper(total))
                    print("h=%s y=(%d,%d,%d) method=%s" % (h, *y, name),
                          "  ".join("%s=%.10g" % (k, float(v)) for k, v in zip(
                              ("trunc", "direct", "propagated", "isolated", "twice_dot", "total"), values)))
            check(jacobi[0] == jacobi[1], "fixed linear solver should tie")
            (d0, t0, c0), (d1, t1, c1) = state_rows
            gap = sq(d0) - sq(d1)
            total_gap = sq(t0) - sq(t1)
            check(total_gap == gap + c0 - c1, "error partition across methods")
            isolated_wins[winner(gap, F(0), d0 == d1)] += 1
            # Changing the Taylor center by e changes the difference of squared
            # errors by exactly -2<e,d0-d1>, not two independent norm errors.
            margin = 2 * radius * norm_upper(sub(d0, d1))
            total_wins[winner(total_gap, margin, d0 == d1)] += 1
            n += 1
        print("h=%s  isolated=%s  total=%s" % (h, tuple(isolated_wins), tuple(total_wins)))
    print("Verified %d matched pairs, %d CG-based RK steps; max true-flow radius %.4g." % (n, 2*n, float(max_radius)))


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--rows"]), "usage: pilot.py [--rows]")
    main("--rows" in sys.argv)
