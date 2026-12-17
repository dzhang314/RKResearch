"""Exact three-moment cut for the maximal-nine distinct late checkpoint."""

from functools import reduce

import sympy as sp


X, p = sp.symbols("X p")
Y = 1 - X
L = Y * (Y - p)**2 / 4
M = Y**2 * (6*Y**2 - 15*p*Y + 10*p**2) / 120


def J(q):
    return sp.Poly(q, X).integrate().as_expr()


coefficients = (
    -6*(55*p**3 - 55*p**2 + 15*p - 1),
    10*(297*p**3 - 308*p**2 + 87*p - 6),
    -165*(3*p - 1)*(15*p**2 - 11*p + 1),
    33*(165*p**3 - 180*p**2 + 54*p - 4),
)
moments = sp.Matrix([
    [J(density*X**(i+3)/(i+3)).subs(X, 1) for i in range(4)]
    for density in (Y*L, Y**2*L, Y*M)
])
for i, c in enumerate(coefficients):
    minor = (-1)**i * moments[:, [j for j in range(4) if j != i]].det()
    assert sp.expand(669207387340800000*minor - p**2*c) == 0


def pp(q):
    return sp.Poly(q, p, domain=sp.QQ)


c0, c1, c2, c3 = map(pp, coefficients)
assert reduce(sp.gcd, (c0, c1, c2, c3)).degree() == 0
F = sum(c*X**i for i, c in enumerate(coefficients))
f = X**2*F
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
df = sp.diff(f, X)
columns = (
    sp.cancel((df + 2*coefficients[0]*F0) / X**2),
    sp.cancel(df / X),
    df,
    sp.cancel(J(f) / X**2),
)


def padded_remainder(q):
    d = sp.degree(q, X)
    assert d <= 4
    return sp.Poly(sp.prem(q, F, X)*coefficients[3]**(2-max(0,d-2)), X)


remainders = [padded_remainder(q) for q in columns]
mat = sp.Matrix([[col.nth(i) for col in remainders] for i in range(3)])
dets = tuple(pp(mat[:, ids].det(method="domain-ge")) for ids in (
    [0, 1, 2], [3, 1, 2], [0, 3, 2], [0, 1, 3]
))
guard = pp(p**2)*c3**4
guard = guard.monic()
assert reduce(sp.gcd, dets) == guard
d, n0, n1, n2 = (z.exquo(guard) for z in dets)
assert tuple(z.degree() for z in (d, n0, n1, n2)) == (12, 12, 12, 12)
assert sp.gcd(d, n0).degree() == 0

r0 = c0*n2**2 - c2*n0*n2 + c3*n0*n1
r1 = c1*n2**2 - c2*n1*n2 + c3*(n1**2 - n0*n2)
assert (r0.degree(), r1.degree()) == (27, 27)
assert sp.gcd(r0, r1).degree() == 0

# Optional preserved-degree small-place cross-check of the two exact gcds.
def at13(poly):
    return sp.Poly(poly.clear_denoms()[1].primitive()[1].as_expr(), p, modulus=13)


good = tuple(at13(z) for z in (d, n0, r0, r1))
assert tuple(z.degree() for z in good) == (12, 12, 27, 27)
assert sp.gcd(*good[:2]).degree() == sp.gcd(*good[2:]).degree() == 0
print(13, 3, tuple(z.degree() for z in good), (0, 0))
