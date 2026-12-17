"""Exact scalar certificate for the quiet eight-anchor, two-active-anchor ERK12 case."""
from functools import lru_cache
from itertools import combinations

from sympy import Matrix, Poly, Rational, groebner, resultant, symbols

Y, a, m = symbols("Y a m")
p = 101
H2 = 2*(2-m)*Y**2 - 3*a*Y + m*a**2
S = Poly((Y-a)*(Y-m*a)*H2, Y)
B = Matrix(4, 3, lambda i, j: sum(
    27720*Rational(1, (i+j+k+2)*(i+j+k+3))*S.nth(k)
    for k in range(5)))
assert all(Poly(e, a, m).domain.is_ZZ for e in B)
C = [Poly(B[list(I), :].det(method="domain-ge"), a, m).primitive()[1]
     for I in combinations(range(4), 3)]
assert [f.degree_list() for f in C] == [(12, 6)]*4
C0 = Poly(C[0].as_expr(), a)
assert C0.LC() == 116424*m**6
assert Poly(C0.nth(0) + 280*(m-2)**3, m).is_zero

R = Poly(resultant(C[0].as_expr(), C[1].as_expr(), a), m)
assert R.degree() == 135
G = R.exquo(Poly(m**36*(m-2)**9, m)).primitive()[1]
assert G.degree() == 90
guard = [int(v) % p for v in (G.LC(), G.eval(0), G.eval(2), 116424, -280)]
assert guard == [18, 52, 34, 72, 23]

def D5(y):
    return 132*y**5 - 330*y**4 + 300*y**3 - 120*y**2 + 20*y - 1

ell = (Y-a)*D5(m*a) + (m*a-Y)*m**2*(6*m**2-15*m+10)*D5(a)
integrand = Poly((1-Y)*H2*ell, Y)
assert integrand.degree() == 4
J = Poly(sum(integrand.nth(k)*(1-Y**(k+1))/(k+1) for k in range(5)), Y)
J = J.exquo(Poly((1-Y)**2, Y))
assert J.degree() == 3

B0 = groebner([G.as_expr(), *(f.as_expr() for f in C)], a, m,
             order="grevlex", modulus=p)
assert list(B0) != [1]

def reduce(f):
    q = Poly(f, a, m, domain="QQ")
    q = Poly.from_dict({k: int(v.numerator)*pow(int(v.denominator), -1, p) % p
                        for k, v in q.terms()}, (a, m), modulus=p)
    return B0.reduce(q.as_expr())[1]

Q = [reduce(f) for f in B[0, :].applyfunc(reduce).cross(B[3, :].applyfunc(reduce))]
F = [reduce(J.nth(i)) for i in range(4)]
M = [[0]*5 for _ in range(5)]
for k in range(3):
    M[k][k:k+3] = Q[::-1]
for k in range(2):
    M[3+k][k:k+4] = F[::-1]

@lru_cache(None)
def det(i, columns):
    if not columns:
        return 1
    return reduce(sum((-1)**j*M[i][v]*det(i+1, columns[:j]+columns[j+1:])
                      for j, v in enumerate(columns) if M[i][v] != 0))

P = det(0, tuple(range(5)))
terms = len(Poly(P, a, m).terms())
assert terms == 60
assert list(groebner([*B0, P], a, m, order="grevlex", modulus=p)) == [1]
print("quiet eight/two", p, R.degree(), G.degree(), guard, terms, "unit")
