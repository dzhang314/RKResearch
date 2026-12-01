"""Exact scalar receipts; no tableaux, branch assumptions or numerical root solving."""
from fractions import Fraction as Q
from itertools import product
import sympy as sp

X, r = sp.symbols("X r")
L = 924*X**6 - 2772*X**5 + 3150*X**4 - 1680*X**3 + 420*X**2 - 42*X + 1
A = sp.Poly(L, X, modulus=101)
for k, expected_denominator, expected_resultant in [(sp.Rational(1, 2), 16, 44),
                                                      (sp.Rational(4, 7), 16807, 51)]:
    den, B = sp.Poly(L.subs(X, k*X), X).clear_denoms(convert=True)
    assert den == expected_denominator
    assert A.resultant(sp.Poly(B, X, modulus=101)) % 101 == expected_resultant
f = 14*r*r - 14*r + 3
R = sp.Poly(sp.resultant(L, L.subs(X, r*X), X), r, modulus=101)
assert R.rem(sp.Poly(f, r, modulus=101)) == sp.Poly(-6*r - 39, r, modulus=101)
assert sp.Poly((50*r+29)*(-6*r-39)+7*f, r, modulus=101) == sp.Poly(1, r, modulus=101)
print("Two modular residues and quadratic remainder/Bézout identity passed.")

d = [33765242898, 169395306766, 380690406958, 619309593041, 830604693233, 966234757101]
bounds = [(Q(1, 2), Q(1, 2)), (Q(4, 7), Q(4, 7)), (Q(311, 1000), Q(312, 1000)),
          (Q(688, 1000), Q(689, 1000))]
p = lambda z: 14*z*z - 14*z + 3
assert all(p(lo)*p(hi) < 0 for lo, hi in bounds[2:])
for a, b in product(d, repeat=2):
    lo, hi = Q(a, b+1), Q(a+1, b)
    assert all(hi < l or h < lo for l, h in bounds)
print("All 36 exact positive Gaussian ratio intervals avoid all candidate intervals.")
