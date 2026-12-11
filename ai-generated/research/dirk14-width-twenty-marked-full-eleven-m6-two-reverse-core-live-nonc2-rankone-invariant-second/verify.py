#!/usr/bin/env python3
"""Exact moving-pencil quotient vs. scaled shifted Legendre cubic."""
import itertools
import sys
import sympy as s

x, a, y = s.symbols("x a y")
K6 = 3432*x**6 - 9504*x**5 + 9900*x**4 - 4800*x**3 + 1080*x**2 - 96*x + 2
K7 = 12870*x**7 - 42042*x**6 + 54054*x**5 - 34650*x**4 + 11550*x**3 - 1890*x**2 + 126*x - 2
for j, K in ((6, K6), (7, K7)):
    assert s.expand((1-x)*K - s.legendre(j, 2*x-1) + s.legendre(j+1, 2*x-1)) == 0
assert s.degree(s.gcd(K6, K7), x) == 0
F = K6.subs(x, a)*K7 - K7.subs(x, a)*K6
L3 = y**3 - s.Rational(3, 2)*y**2 + s.Rational(3, 5)*y - s.Rational(1, 20)
assert all(s.integrate(y**k*L3, (y, 0, 1)) == 0 for k in range(3))

if len(sys.argv) > 1 and sys.argv[1] == "direct":
    # Independent difference-quotient construction.
    def dq(poly):
        p = s.Poly(poly, x)
        return s.Add(*(p.nth(k)*sum(x**j*a**(k-1-j) for j in range(k))
                       for k in range(1, p.degree()+1)))
    R = s.expand(K6.subs(x, a)*dq(K7) - K7.subs(x, a)*dq(K6))
else:
    R = s.Poly(F, x, domain=s.QQ[a]).exquo(s.Poly(x-a, x, domain=s.QQ[a])).as_expr()
assert s.expand((x-a)*R - F) == 0
r = s.Poly(s.rem(s.expand(R.subs(x, a*y)), L3, y), y)
C, B, A = (r.nth(i) for i in range(3))
if len(sys.argv) > 1 and sys.argv[1] == "direct":
    assert s.degree(s.gcd(s.gcd(A, B), C), a) == 0
    l2, l1, l0 = s.Rational(-3, 2), s.Rational(3, 5), s.Rational(-1, 20)
    D1 = l1*A*A - A*C - (l2*A-B)*B
    D0 = l0*A*A - (l2*A-B)*C
    assert s.degree(D1, a) == s.degree(D0, a) == 24
    assert s.Poly(s.gcd(D1, D0), a, domain=s.QQ).monic().as_expr() == a
else:
    cols = [s.Poly(s.rem(r.as_expr()*y**j, L3, y), y) for j in range(3)]
    M = s.Matrix([[p.nth(i) for p in cols] for i in range(3)])
    g = s.Poly(0, a, domain=s.QQ)
    for ii in itertools.combinations(range(3), 2):
        for jj in itertools.combinations(range(3), 2):
            p = s.Poly(s.expand(M.extract(ii, jj).det()), a, domain=s.QQ)
            assert p.degree() == 24
            g = s.gcd(g, p)
    assert g.as_expr() == 1
print("Moving-pencil quotient: shared scaled Legendre cubic divisor of degree >= 2 excluded for every a != 0.")
