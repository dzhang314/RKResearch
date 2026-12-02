#!/usr/bin/env python3
"""Exact primitive-moment matrix obstruction over QQ (SymPy 1.14.0)."""
from itertools import combinations

import sympy as s

Y, t, u = s.symbols("Y t u")
J2 = Y**2 - s.Rational(6, 5)*Y + s.Rational(3, 10)
J3 = Y**3 - s.Rational(12, 7)*Y**2 + s.Rational(6, 7)*Y - s.Rational(4, 35)


def scaled_moment(polynomial, k):
    """Integral Y**(k+1) P(Y) from 0 to t, divided by t**(k+2)."""
    return s.expand(sum(c*t**a / (a + k + 2)
                        for (a,), c in s.Poly(polynomial, Y).terms()))


def strip(minor):
    """Remove rational content and the monomial t**k, but no other factor."""
    p = s.Poly(minor, u, t, domain=s.QQ)
    if p.is_zero:
        return p
    _, integral = p.clear_denoms()
    _, primitive = integral.primitive()
    d = min(e_t for (e_u, e_t), _ in primitive.terms())
    q = s.Poly.from_dict({(a, b-d): c
                         for (a, b), c in primitive.terms()}, (u, t),
                        domain=s.QQ)
    assert p.rem(q) == 0
    quotient = p.exquo(q)
    assert len(quotient.terms()) == 1
    assert quotient.terms()[0][0] == (0, d)
    return q


def maximal_minors(S, columns):
    M = s.Matrix([[scaled_moment(S*B, k) for B in columns]
                  for k in range(5)])
    return [strip(M[list(rows), :].det(method="domain-ge"))
            for rows in combinations(range(5), len(columns))]


def report(name, minors, expected_count, t_degree, u_degree):
    assert len(minors) == expected_count
    assert all(not p.is_zero for p in minors)
    assert all(p.degree(t) == t_degree and p.degree(u) == u_degree
               for p in minors)
    print(f"{name}: {len(minors)} exact stripped minors, "
          f"bidegree (t,u)=({t_degree},{u_degree})", flush=True)


def main():
    for P in (J2, J3):
        assert all(scaled_moment(P, k).subs(t, 1) == 0 for k in (0, 1))
    assert J2.subs(Y, 1) == s.Rational(1, 10)
    assert J3.subs(Y, 1) == s.Rational(1, 35)
    u0 = -J3.subs(Y, 1)/J2.subs(Y, 1)
    assert u0 == -s.Rational(2, 7)
    print("deg 2 with head-root target: impossible, J2(1)=1/10")

    dormant = [(Y-1)*Y**j for j in range(3)]
    unrestricted = [Y**j for j in range(4)]
    for name, S, columns, n, deg in (
        ("deg 2, dormant target", J2, dormant, 10, 9),
        ("deg 3, head-root target", J3+u0*J2, unrestricted, 5, 12),
    ):
        minors = maximal_minors(S, columns)
        report(name, minors, n, deg, 0)
        g = s.Poly(0, t, domain=s.QQ)
        for p in minors:
            g = g.gcd(s.Poly(p.as_expr(), t, domain=s.QQ))
        assert g == s.Poly(1, t, domain=s.QQ)
        print("  gcd in QQ[t] = 1", flush=True)

    minors = maximal_minors(J3 + u*J2, dormant)
    report("deg 3, dormant target", minors, 10, 12, 3)
    G = s.groebner([p.as_expr() for p in minors], u, t,
                   order="lex", domain=s.QQ, method="f5b")
    shift = u - s.Rational(8, 21)
    expected = [shift**3, t*shift**2, t**2*shift, t**3]
    assert G.polys == [s.Poly(p, u, t, domain=s.QQ) for p in expected]
    assert G.reduce(t**3)[1] == 0
    print("  exact QQ[u,t] reduced basis: "
          "(u-8/21)^3, t(u-8/21)^2, t^2(u-8/21), t^3")
    print("all nonzero t cases excluded")


if __name__ == "__main__":
    main()
