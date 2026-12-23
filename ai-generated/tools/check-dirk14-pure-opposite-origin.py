"""Exact complete-right terminal obstruction for the pure opposite fifth."""
from itertools import combinations
import sympy as s

X, t = s.symbols("X t")
D6 = s.Poly(s.diff(s.legendre(7, 2*X-1), X), X).monic().as_expr()
D5 = s.Poly(s.diff(s.legendre(6, 2*X-1), X), X).monic().as_expr()
Q = (X-t)*s.diff(X*(X-1)*(X-t), X)


def col(f):
    remainder = s.Poly(s.rem(f, Q, X), X)
    boundary = t*s.diff(f, X).subs(X, 0)+(27*t+1)*f.subs(X, 0)
    return s.Matrix([remainder.nth(i) for i in range(3)]+[boundary])


M = s.Matrix.hstack(col(X*D6), col(D6), col(D5))
# The first two minors already suffice, but check the whole rank criterion.
minors = [s.expand(M[list(I), :].det()) for I in combinations(range(4), 3)]
assert [s.degree(p, t) for p in minors] == [9, 11, 11, 11]
assert s.gcd_list(minors) == 1
print("pure opposite, both endpoints complete right: four QQ minors, gcd 1")
