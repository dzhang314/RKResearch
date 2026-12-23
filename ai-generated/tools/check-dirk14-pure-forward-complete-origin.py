"""Exact rational replay for three pure-forward repeated-origin inventories.

Use PYTHONPATH to select an optional python-flint installation; the
identities and resultants are all over QQ, not finite-field tests.
"""
from itertools import combinations
import sympy as s

X, a, x, b = s.symbols("X a x b")
D = s.Poly(s.diff(s.legendre(7, 2 * X - 1), X), X).monic().as_expr()


def integrate(poly):
    return s.expand(sum(c / s.Integer(i + 1)
                        for (i,), c in s.Poly(s.expand(poly), X).terms()))


def check(F, divisor, extra_factor, left, right, v, w, nonzero, expected, expected_gcd=1):
    G = s.diff(F, X)
    quotient, remainder = s.div(G, divisor, X)
    assert remainder == 0
    Q = quotient * extra_factor
    assert s.degree(Q, X) == 4

    def strip(poly):
        poly = s.Poly(poly, v, w, domain=s.QQ)
        guard = s.Poly(nonzero, v, w, domain=s.QQ)
        while (factor := s.gcd(poly, guard)).total_degree() > 0:
            poly = poly.exquo(factor)
        return poly.as_expr()

    JF = s.integrate(s.expand(F), X)
    JF -= JF.subs(X, 0)
    primitive = strip(left * D.subs(X, left) * JF.subs(X, right)
                      - right * D.subs(X, right) * JF.subs(X, left))
    moments = [integrate(X * (1 - X) * Q * X**i) for i in range(8)]
    M = s.Matrix(5, 4, lambda i, j: moments[i+j])
    rows = list(combinations(range(5), 4))[:2]
    resultants = [s.resultant(strip(M[list(I), :].det(method="domain-ge")),
                              primitive, w) for I in rows]
    assert [s.degree(R, v) for R in resultants] == [expected] * 2
    assert s.expand(s.gcd(*resultants) - expected_gcd) == 0
    print(f"QQ resultant degrees {expected}, {expected}; gcd {expected_gcd}")


# Both literal abscissae are complete left labels.
check(X**2 * (X-1)**2 * (X-x) * (X-b), X*(X-1), X-x,
      1, x, x, b, x*(x-1)*(x-b)*D.subs(X, x), 32)
# The repeated middle zero has abscissa one.
check(X**2 * (X-a)**2 * (X-1) * (X-b), X, 1,
      a, 1, a, b, a*(a-1)*(b-1)*D.subs(X, a), 36)

# One is a strict-prefix split label, so F'(1)=0. The
# leading coefficient of F is scaled by den to avoid division.
den = 2*a*x - 3*a - 4*x + 5
num = 3*a*x - 4*a - 5*x + 6
check(X**2 * (X-a)**2 * (X-x) * (den*X-num), X*(X-1), X-x,
      a, x, x, a,
      a*(a-1)*x*(x-1)*(x-a)*D.subs(X,a)*D.subs(X,x)*den*(x*den-num),
      180, (x-1)**8)
