"""Exact denominator-cleared certificate for the weight-X cubic primitive gate.

This is univariate exact arithmetic after obtaining a genuine linear read of
the monic cubic's free quadratic coefficient. No resultant or root selection.
"""
import json
from pathlib import Path

import sympy as s

x, X, u = s.symbols("x X u")
J5 = 462 * X**5 - 1260 * X**4 + 1260 * X**3 - 560 * X**2 + 105 * X - 6
J6 = 1716 * X**6 - 5544 * X**5 + 6930 * X**4 - 4200 * X**3 + 1260 * X**2 - 168 * X + 7
j5, j6 = J5.subs(X, x), J6.subs(X, x)


def primitive_integer(expr, *gens):
    denominator, p = s.Poly(expr, *gens, domain=s.QQ).clear_denoms(convert=True)
    content, p = p.primitive()
    return s.Rational(content, denominator), p.as_expr()


def eval_coeffs(poly, generator=x):
    p = s.Poly(poly, generator, domain=s.ZZ)
    return [int(p.nth(i)) for i in range(p.degree() + 1)]


def rows(poly):
    p = s.Poly(poly, u)
    return [eval_coeffs(p.nth(i)) for i in range(p.degree() + 1)]


def pair(z):
    return [int(z.p), int(z.q)]


def integer_bezout(f, g):
    p, q, one = s.gcdex(s.Poly(f, x, domain=s.QQ), s.Poly(g, x, domain=s.QQ))
    assert one.as_expr() == 1
    d = s.ilcm(*(c.q for c in p.all_coeffs() + q.all_coeffs()))
    a, b = p.as_expr() * d, q.as_expr() * d
    assert s.Poly(a * f + b * g - d, x).is_zero
    return {"a": eval_coeffs(a), "b": eval_coeffs(b), "constant": int(d)}


def certificate():
    # If P=X^3+u X^2+v X+w and the two primitive tests at x≠0 vanish,
    # the two divided equations uniquely fix v,w. The determinant is nonzero.
    v, w = s.symbols("v w")
    eqs = [x**3 / 5 + u * x**2 / 4 + v * x / 3 + w / 2,
           x**3 / 6 + u * x**2 / 5 + v * x / 4 + w / 3]
    vw = s.solve(eqs, (v, w))
    assert all(s.expand(e.subs(vw)) == 0 for e in eqs)
    assert s.expand(vw[v] + s.Rational(6, 5) * x * (u + x)) == 0
    assert s.expand(vw[w] - s.Rational(3, 10) * x**2 * u - s.Rational(2, 5) * x**3) == 0
    assert s.det(s.Matrix([[x / 3, s.Rational(1, 2)], [x / 4, s.Rational(1, 3)]])) == -x / 72
    p3 = X**3 + u * X**2 + vw[v] * X + vw[w]
    num = j5 * J6 - j6 * J5
    Q, residue = s.div(num, X - x, X)
    assert residue == 0
    rem = s.Poly(s.rem(Q, p3, X), X)
    rscales, e = zip(*(primitive_integer(rem.nth(j), x, u) for j in (2, 1, 0)))
    E0, E1, E2 = e
    assert [s.factor(s.Poly(E, u).nth(3) / j5) for E in e] == [-110, 3960*x, -990*x**2]
    d1scale, D1 = primitive_integer(E1 + 36 * x * E0, x, u)
    d2scale, D2 = primitive_integer(E2 - 9 * x**2 * E0, x, u)
    assert [s.factor(s.Poly(E, u).nth(2) / j5) for E in (D1, D2)] == [198*x**2, -132*x**3]
    linscale, lin = primitive_integer(D2 + s.Rational(2, 3) * x * D1, x, u)
    L, minusN = s.Poly(lin, u).all_coeffs()
    N = -minusN
    assert s.expand(L - (-33 * x**4 * j5)) == 0
    projected = []
    for row, denom, degree in ((E0, j5, 30), (D1, x**2 * j5, 20)):
        p = s.Poly(row, u)
        d = p.degree()
        clear = s.expand(sum(c * N**i * L**(d-i) for (i,), c in p.terms()))
        reduced, r = s.div(clear, denom, x)
        assert r == 0
        scale, F = primitive_integer(reduced, x)
        assert s.degree(F, x) == degree
        assert s.Poly(clear - scale * denom * F, x).is_zero
        projected.append((scale, F))
    (fscale, F), (gscale, G) = projected
    return {
        "jacobi": [eval_coeffs(j5), eval_coeffs(j6)],
        "jacobi_bezout": integer_bezout(j5, j6),
        "remainder": [rows(E) for E in e],
        "remainder_scales": [pair(c) for c in rscales],
        "quadratics": [rows(d) for d in (D1, D2)],
        "quadratic_scales": [pair(c) for c in (d1scale, d2scale)],
        "linear_scale": pair(linscale),
        "linear_left": eval_coeffs(L),
        "linear_right": eval_coeffs(N),
        "projected": [eval_coeffs(F), eval_coeffs(G)],
        "projected_scales": [pair(c) for c in (fscale, gscale)],
        "projected_bezout": integer_bezout(F, G),
    }


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    arg = parser.parse_args()
    path = Path(__file__).with_name("certificate.json")
    data = certificate()
    if arg.write:
        path.write_text(json.dumps(data, indent=2) + "\n")
    else:
        assert data == json.loads(path.read_text()), "immutable receipt differs"
    print("Two primitive equations, exact linear read, and degree 30 + 20 exact Bézout verified.")
