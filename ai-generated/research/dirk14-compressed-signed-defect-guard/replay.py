"""Outward guards for all suffix deformations on one live scalar sheet."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, prod
from pathlib import Path
import json
import sys

from flint import arb as Ball, arb_mat as Mat, arb_poly as Poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dirk14-twenty-one-restored"))
import real21 as source


def ball(x):
    return Ball(str(x))


def box(lo, hi):
    return ball((lo + hi) / 2) + Ball(0, ball((hi - lo) / 2).upper())


def cofactors(nodes):
    return [
        prod(source.nz(x - y) for j, y in enumerate(nodes) if j != i)
        for i, x in enumerate(nodes)
    ]


def old_guards(A, x):
    old = [row[:8] for row in A[:8]]
    c = [1 - z for z in x[:8]]
    scale = source.nz(c[5])
    ratio = c[7] / scale
    data = json.loads(
        (HERE.parent / "dirk13-two-free-copy-eight-bank/generic-eight.json").read_text()
    )

    def value(v):
        p, q = map(Poly, v)
        return p(ratio) / source.nz(q(ratio))

    decoder = [
        [value(v) / scale**j for v in row] for j, row in enumerate(data["D"])
    ]
    a2 = [source.dot(row, [t**2 for t in c]) for row in old]
    aa2 = [source.dot(row, a2) for row in old]
    h = [v - t**3 / 3 for v, t in zip(a2, c)]
    feature = [[v**j for v in c] for j in range(6)] + [
        h,
        [v * z for v, z in zip(c, h)],
    ]
    df = source.nz(Mat(feature).det())
    shallow = [
        [t**6 for t in c],
        [t**3 * v for t, v in zip(c, a2)],
        [t**2 * v for t, v in zip(c, aa2)],
        [v * v for v in a2],
    ]
    coeff = list(map(ball, ("1", "1/3", "1/12", "1/9")))
    # The top four coefficients are an invertible coordinate choice on BP3.
    dg = source.nz(
        Mat(
            [
                [-source.dot(decoder[j], tree) for j in range(3, 6)] + [d]
                for tree, d in zip(shallow, coeff)
            ]
        ).det()
    )
    print("Actual eight old feature determinant:", df.str(20))
    print("Four actual shallow size-seven residuals:", dg.str(20))


def minor_terms(nodes, scalars, keep):
    # Cauchy--Binet, with every Vandermonde square evaluated only once.
    return [
        [
            (
                subset,
                prod(scalars[i] for i in subset)
                * prod((nodes[i] - nodes[j]) ** 2 for i, j in combinations(subset, 2)),
            )
            for subset in combinations(keep, size)
        ]
        for size in range(1, 4)
    ]


def bernstein_bounds(P, lo, hi):
    # Exact affine substitution with outward polynomial arithmetic.
    linear = Poly([ball(lo), ball(hi - lo)])
    shifted = Poly([])
    for coefficient in reversed(P.coeffs()):
        shifted = shifted * linear + coefficient
    deg = P.degree()
    return [
        sum((shifted[j] * comb(i, j) / comb(deg, j) for j in range(i + 1)), Ball(0))
        for i in range(deg + 1)
    ]


def positive_cover(lo, hi, denom0, terms, limit=14):
    keep = {i for entries in terms for subset, _ in entries for i in subset}
    lo, hi = Fraction(lo), Fraction(hi)
    scale = 10**11
    lo, hi = scale * lo, scale * hi
    assert all(0 not in scale * denom0[i] + box(lo, hi) for i in keep)
    signed = prod(source.sign(scale * denom0[i] + ball((lo + hi) / 2)) for i in keep)
    factors = {i: Poly([scale * denom0[i], 1]) for i in keep}
    polys = [
        sum(
            (v * prod(factors[i] for i in keep if i not in indices)
             for indices, v in group),
            Poly([]),
        ) * signed
        for group in terms
    ]
    # Positive scalar scale**size and constant denominator sign have been
    # removed. Forming the numerator first retains cancellation in d.
    pending = [(lo, hi, 0)]
    checked = 0
    lower = [None] * 3
    while pending:
        ll, hh, depth = pending.pop()
        tests = [min(v.lower() for v in bernstein_bounds(p, ll, hh)) for p in polys]
        if all(t > 0 for t in tests):
            checked += 1
            for k, t in enumerate(tests):
                lower[k] = t if lower[k] is None else min(lower[k], t)
            continue
        assert depth < limit, (ll, hh)
        mm = (ll + hh) / 2
        pending.extend([(ll, mm, depth + 1), (mm, hh, depth + 1)])
    return checked, lower


def seven_pencil(late, weights, L):
    # These two pencil forms are only claimed squarefree at zero slack.
    # Degree-seven discrepancies have cofactor numerator of degree <=3.
    k = [1 / (w * t**2) for w, t in zip(weights, L)]
    moments = [sum(u * x**j for u, x in zip(k, late)) for j in range(8)]
    entries = [
        [Poly([moments[i + j + 1], -moments[i + j]]) for j in range(4)]
        for i in range(4)
    ]
    F = sum(
        ((-1)**sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
         * prod(entries[i][p[i]] for i in range(4))
         for p in permutations(range(4))),
        Poly([]),
    )
    lead = source.nz(F[4])
    f = [F[i] / lead for i in range(4)] + [Ball(1)]
    df = [(i + 1) * f[i + 1] for i in range(4)]
    rows = [[Ball(0)] * j + f + [Ball(0)] * (2 - j) for j in range(3)]
    rows += [[Ball(0)] * j + df + [Ball(0)] * (3 - j) for j in range(4)]
    res = source.nz(Mat(rows).det())
    print("At zero slack, quartic pencil leading coefficient:", lead.str(16))
    print("At zero slack, monic quartic pencil resultant:", res.str(16))


def run():
    A, w = source.build()
    X = [1 - source.esum(row) for row in A]
    old_guards(A, X)
    labels = [i for i in range(8, 21) if i != 19]
    late = [X[i] for i in labels]
    w[17] += w[19]
    active = [0, 5, 7, *labels]
    s = [X[i] for i in active]
    omega = cofactors(s)
    L = cofactors(late)
    alpha = [source.nz(w[i]) * d for i, d in zip(active, omega)]
    minus, plus = 7, 4
    low, high = -alpha[3 + minus], -alpha[3 + plus]
    assert low < 0 < high
    for j, a in enumerate(alpha):
        if j not in (3 + minus, 3 + plus):
            assert -a < low or -a > high
    assert ball("-1.98e-11") < low < ball("-1.95e-11")
    assert high < ball("1.289e-10")
    print("Live central scalar sheet bounded by:", low.str(16), high.str(16))

    fixed = [
        sum((x - ball("1/32")) * x**k / (w[i] * ell**2)
            for x, i, ell in zip(late, labels, L))
        for k in range(5)
    ]
    ds = [Mat([[fixed[i + j] for j in range(m)] for i in range(m)]).det()
          for m in range(1, 4)]
    assert all(v > 0 for v in ds)
    print("Fixed-weight Sylvester minors:", [v.str(16) for v in ds])

    def certify(lo, hi, kill_minus):
        omit = {plus, minus} if kill_minus else {plus}
        keep = [i for i in range(12) if i not in omit]
        # Actual multiplier exactly zero at omitted clocks: never divide
        # by an omitted site's possibly vanishing weight.
        q = [
            (v - ball("1/32"))
            * (late[plus] - v)
            * (v - late[minus] if kill_minus else 1)
            for v in late
        ]
        terms = minor_terms(
            late, [qi * d / l**2 for qi, d, l in zip(q, omega[3:], L)], keep
        )
        cells, bounds = positive_cover(lo, hi, alpha[3:], terms)
        print(
            "Strict positive Sylvester minors on", lo, hi,
            "cells", cells, "numerator lower", [v.str(8) for v in bounds],
        )

    certify("-1.98e-11", "-1.95e-11", True)
    certify("-1.95e-11", "1.289e-10", False)
    seven_pencil(late, [w[i] for i in labels], L)


if __name__ == "__main__":
    run()
