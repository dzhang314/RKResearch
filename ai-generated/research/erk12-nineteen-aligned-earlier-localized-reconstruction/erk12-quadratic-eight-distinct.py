"""Exact four-node obstruction for the eight-distinct ERK12 quadratic fit."""
from sympy import Matrix, Poly, Rational, symbols

X, t = symbols("X t")
D5 = 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1
D4 = 42*X**4 - 84*X**3 + 56*X**2 - 14*X + 1
columns = [D5, D4, X*D5]
q = Poly(X**2 - Rational(6, 5)*t*X + Rational(3, 10)*t**2, X)
remainders = [Poly(v, X).rem(q).as_expr() for v in columns]
minors = []
for a in [1, Rational(3, 4)]:
    rows = [[v.subs(X, a*t) for v in columns]]
    rows += [[v.coeff(X, j) for v in remainders] for j in [0, 1]]
    p = Poly(Matrix(rows).det(), t).exquo(Poly(t**2, t))
    p = p.clear_denoms()[1].primitive()[1]
    assert p.degree() == 12
    minors.append(p)

reductions = [Poly(p, t, modulus=13) for p in minors]
assert [p.degree() for p in reductions] == [12, 12]
assert reductions[0].gcd(reductions[1]).degree() == 0
print("Both reduced minors have degree 12 and are coprime modulo 13.")
