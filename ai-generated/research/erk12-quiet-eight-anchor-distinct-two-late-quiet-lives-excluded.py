"""Exact ordinary-hull/conic certificate for the measured distinct quiet 11/12 cut."""
from functools import reduce
from itertools import combinations

from sympy import Matrix, Poly, Rational, groebner, resultant, symbols

Y, a, m, k = symbols("Y a m k")
H2 = 2*(2-m)*Y**2 - 3*a*Y + a*a*m
D = m+(3*m-4)*k
H = Poly((Y-a)*H2*(4*Y**2-a*(3*k+5)*Y+4*a*a*k)*(D*Y-4*a*k*(m-1)),
         Y, k)
B = Matrix(4, 3, lambda i, j: sum(
    27720*Rational(1, (n+i+2)*(n+i+3))*H.coeff_monomial(Y**n*k**j)
    for n in range(7)))
assert all(Poly(v, a, m).domain.is_ZZ for v in B)
C = [Poly(B[list(ix), :].det(method="domain-ge"), a, m)
     .exquo(Poly(a**3*m*(m-1), a, m)).primitive()[1].as_expr()
     for ix in combinations(range(4), 3)]
assert [Poly(f, a, m).degree_list() for f in C] == [(12, 4)]*4
R = [Poly(resultant(C[0], f, a), m) for f in C[1:]]
assert [r.degree() for r in R] == [96, 96, 96]
G = reduce(Poly.gcd, R).primitive()[1]
F = G.exquo(Poly(m**9*(m-2)**9*(15*m-13)*(6*m-5)**2, m)).primitive()[1]
assert F.degree() == 48

rational = [reduce(Poly.gcd, [Poly(f.subs(m, v), a) for f in C]).as_expr()
            for v in (Rational(13, 15), Rational(5, 6))]
assert rational == [a, 1]
P = Poly(C[0], a)
assert P.LC() == (582120*m**3*(6*m-5)).expand()
assert Poly(P.nth(0) + 280*(m-2)**3*(15*m-13),m).is_zero

p = 113
Fm = Poly(F.as_expr(), m, modulus=p)
guards = [int(v)%p for v in (F.LC(), F.eval(0), F.eval(2))]
assert guards == [102, 109, 48]
assert all(Fm.gcd(Poly(v, m, modulus=p)).degree() == 0
           for v in (P.LC(), P.nth(0)))
B0 = groebner([F.as_expr(), *C], a, m, order="grevlex", modulus=p)
assert list(B0) != [1]

def rem(f):
    return B0.reduce(Poly(f, a, m, modulus=p).as_expr())[1]

Bmod = B.applyfunc(rem)
cones = []
for i, j in combinations(range(4), 2):
    v0, v1, v2 = [rem(v) for v in Bmod[i, :].cross(Bmod[j, :])]
    cones.append(rem(v1*v1-v0*v2))
assert list(groebner([*B0, *cones], a, m, order="grevlex", modulus=p)) == [1]
print("quiet eight/three distinct live11/12", p, F.degree(), rational, guards, len(cones), "unit")
