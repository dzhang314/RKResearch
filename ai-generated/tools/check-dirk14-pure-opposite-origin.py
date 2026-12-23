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

# The remaining terminal split. Work with the symmetric sum and product
# of the two proper complete-right clocks (s0, p0 here called a, b).
a, b, z = s.symbols("a b z")
P = X**2-a*X+b
H = X*(X-1)*P*(X-z)
J = s.integrate(s.expand(H), X)
F = J.subs(X, 1)-J
rem = s.Poly(s.rem(F-F.subs(X, 0)*D6/D6.subs(X, 0), P, X), X)
u, v = rem.nth(0), rem.nth(1)
u0, u1 = u.subs(z, 0), s.diff(u, z)
v0, v1 = v.subs(z, 0), s.diff(v, z)
guard = b*(1-a+b)*(a*a-4*b)


def strip(poly):
    poly = s.Poly(poly, a, b, domain=s.QQ)
    g = s.Poly(guard, a, b, domain=s.QQ)
    while (d := s.gcd(poly, g)).total_degree() > 0:
        poly = poly.exquo(d)
    return poly.as_expr()


D = strip(u0*v1-v0*u1)


def col_split(f):
    r = s.Poly(s.rem(f, P, X), X)
    return s.Matrix([r.nth(0), r.nth(1),
                     b*s.diff(f, X).subs(X, 0)+(26*b+a)*f.subs(X, 0)])


E = strip(s.Matrix.hstack(*(col_split(f) for f in (X*D6, D6, D5))).det())
assert s.degree(D, b) == s.degree(E, b) == 5
R = s.resultant(D, E, b)
factors = s.factor_list(R)[1]
assert len(factors) == 1 and factors[0][1] == 1
R = factors[0][0]
assert s.degree(R, a) == 30

# The characteristic-zero number field has the following degree-one
# residue. Preserve the leading coefficient and simple root.
prime, aa, bb, zz = 251, 76, 140, 111


def modq(c):
    c = s.Rational(c)
    return int(c.p)*pow(int(c.q), -1, prime) % prime


def modval(poly, **values):
    return modq(poly.subs({str(k): v for k, v in values.items()}))


rr = s.Poly(R, a, domain=s.QQ)
assert modq(rr.LC()) != 0
assert modq(R.subs(a, aa)) == 0
assert modq(s.diff(R, a).subs(a, aa)) != 0


def modpoly(poly):
    pp = s.Poly(poly.subs(a, aa), b, domain=s.QQ)
    return s.Poly.from_dict({j: modq(c) for j, c in pp.terms()},
                            b, modulus=prime)


d, e = modpoly(D), modpoly(E)
assert d.degree() == e.degree() == 5
assert s.gcd(d, e).monic() == s.Poly(b-bb, b, modulus=prime)
rows = [[int((f*b**i).as_poly(b).nth(j)) % prime for j in range(10)]
        for f in (d.as_expr(), e.as_expr()) for i in range(5)]
# Verify the positive-power rank 9, so a unit minor recovers b
# in the characteristic-zero number field with the same residue.
M = [row[1:] for row in rows]
rank = 0
for j in range(9):
    k = next((k for k in range(rank, len(M)) if M[k][j] % prime), None)
    if k is None:
        continue
    M[rank], M[k] = M[k], M[rank]
    inv = pow(M[rank][j], -1, prime)
    M[rank] = [(v*inv) % prime for v in M[rank]]
    for k in range(rank+1, len(M)):
        c = M[k][j]
        M[k] = [(a0-c*b0) % prime for a0,b0 in zip(M[k], M[rank])]
    rank += 1
assert rank == 9
at = {a: aa, b: bb}
assert modq(guard.subs(at)) != 0
assert modq(u1.subs(at)) == 170
assert modq((u0+zz*u1).subs(at)) == modq((v0+zz*v1).subs(at)) == 0


def col_third(f):
    r = s.Poly(s.rem(f, P*(X-z), X), X)
    return s.Matrix([r.nth(i) for i in range(3)])


third = s.Matrix.hstack(*(col_third(f) for f in (X*D6, D6, D5))).det()
assert modq(third.subs({**at, z: zz})) == 68
print("pure opposite, split terminal: degree-30 irreducible; residue 251 contradiction 68")
