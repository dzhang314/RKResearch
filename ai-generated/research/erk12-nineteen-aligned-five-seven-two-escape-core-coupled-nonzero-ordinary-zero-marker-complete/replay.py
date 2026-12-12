#!/usr/bin/env python3
# The only new arithmetic needed for the dispatcher is the fixed half-clock guard.
from sympy import Poly, Rational, QQ, symbols
X = symbols('X')
D = 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1
F = X*D
D = Poly(D, X, domain=QQ)
F = Poly(F, X, domain=QQ)
assert F.gcd(F.diff()).degree() == 0
assert D.gcd(F.compose(Poly(Rational(1, 2)*X, X, domain=QQ))).degree() == 0
print('The six fixed roots are simple, and no half of a D5 root is a root of F.')
