#!/usr/bin/env python3
"""Exact diagonal resultant for the anchored Radau cubic-head obstruction."""

import sympy as s

X, a, c = s.symbols("X a c")
M = s.Matrix(6, 6, lambda i, j: s.Rational(1, i+j+2))
p_c = s.Poly((s.Matrix([[X**i for i in range(6)]])
              * M.inv() * s.Matrix([c**i for i in range(6)]))[0], X)
D = p_c.eval(a)
G_via_coeffs = sum(p_c.nth(i) * a**(i-1) *
                   sum(s.Rational(1, j+2) for j in range(i)) for i in range(1, 6))
quotient, remainder = s.div(p_c.as_expr()-D, X-a, X)
assert s.expand(remainder) == 0
assert s.expand(s.integrate(X*quotient, (X, 0, a)) - a**2*G_via_coeffs) == 0


def primitive(expr, *gens):
    return s.Poly(expr, *gens).clear_denoms()[1].primitive()[1]


D = primitive(D, a, c)
G = primitive(G_via_coeffs, a, c)
assert D.degree_list() == (5, 5)
assert G.degree_list() == (4, 5)
Rfull = s.Poly(s.resultant(D.as_expr(), G.as_expr(), a), c)
content, R = Rfull.primitive()
assert abs(content) == 1565256
assert R.degree() == 45 and R.diff().degree() == 44
assert s.gcd(R, R.diff()).degree() == 0
F = s.Poly(R, c, modulus=13)
assert F.degree() == 45 and F.diff().degree() == 44
assert int(F.LC()) % 13 == 9 and int(F.diff().LC()) % 13 == 2

# Replay the same Sylvester determinant over the integer coefficient
# representatives of F13 and reduce at the end. Global degrees in a
# remain 5 and 4; resultant is a polynomial expression in these inputs.
D13 = s.Poly(D, a, c, modulus=13)
G13 = s.Poly(G, a, c, modulus=13)
assert (D13.degree(a), G13.degree(a)) == (5, 4)
res13 = s.Poly(s.resultant(D13.as_expr(), G13.as_expr(), a), c, modulus=13)
assert res13 == F.mul_ground(content)

r = [6, 1, 1, -6, 2, -5, -1, -2, -2, -6, -5, 2, 5, 0, 5, 0, 4, -2,
     -3, 1, -4, 2, 5, 6, 6, -1, -1, 2, -1, -5, -6, -3, 2, -6, -5, 2,
     3, -4, -2, 0, -2, -5, 4, -2, 6, -4]
left = [-5, 5, -4, 6, 0, 0, -6, 4, 0, 5, 4, 6, -4, 3, 5, 0, 3, 4, 6,
        2, -4, -5, 5, -6, 0, -3, 3, 5, 2, 1, 1, -2, 2, 3, -6, -4, -2,
        -3, 2, 0, 0, -5, -4, 4]
right = [5, 4, 2, 0, -2, 1, -2, 1, -5, -5, 2, -4, 1, 0, -4, 6, 1, -2,
         -4, 1, 2, -5, 0, -3, -1, -5, -1, -3, -5, 0, -4, -6, -2, 5,
         1, -3, -5, 1, -3, -2, 6, -6, 6, 3, -5]


def fp(cs):
    return s.Poly(sum(k*c**i for i, k in enumerate(cs)), c, modulus=13)


assert fp(r) == F
assert fp(left)*F + fp(right)*F.diff() == s.Poly(1, c, modulus=13)
print("true cubic-head diagonal resultant degree 45; exact squarefree and mod-13 Bezout PASS")
