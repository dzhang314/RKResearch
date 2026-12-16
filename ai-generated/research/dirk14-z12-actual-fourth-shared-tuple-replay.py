"""Exact certificate for the fourth reversed live tuple. No branch sampling."""
from sympy import Poly, QQ, Rational as Q, resultant, symbols

v, z, rho = symbols("v z rho")
L = lambda x: 3432*x**7-12012*x**6+16632*x**5-11550*x**4+4200*x**3-756*x**2+56*x-1
D = lambda x: 429*x**6-1287*x**5+1485*x**4-825*x**3+225*x**2-27*x+1
A = lambda x: (1-x)*D(x)+L(x)
assert Poly(L(z).diff(z)-56*D(z), z).is_zero
assert Poly(A(v), v, domain=QQ).gcd(Poly(L(v), v, domain=QQ)).degree() == 0

H3 = z**3-Q(12, 7)*z**2+Q(6, 7)*z-Q(4, 35)
H2 = z**2-Q(6, 5)*z+Q(3, 10)
for h, d in ((H3, 3), (H2, 2)):
    for q in range(d):
        assert sum(a / (i[0]+q+2) for i, a in Poly(h, z).terms()) == 0

H = H3+rho*H2
num = Poly(L(v*z)*A(v)-L(v)*A(v*z), z, v)
B = num.exquo(Poly(v*(z-1), z, v))
domain = QQ.poly_ring(v, rho)
r = Poly(B.as_expr(), z, domain=domain).rem(Poly(H, z, domain=domain))
R = [Poly(r.nth(i), rho, domain=QQ.poly_ring(v)) for i in range(3)]
assert [f.degree() for f in R] == [4, 4, 4]

aux = Poly(8*A(v)-7*L(v), v, domain=QQ)
assert aux.degree() == 6
factor = Poly(v**24, v, domain=QQ)*aux**4
out = []
for j, expected in [(1, 82), (2, 63)]:
    raw = Poly(resultant(R[0].as_expr(), R[j].as_expr(), rho), v, domain=QQ)
    assert raw.degree() == 96
    normalized = raw.exquo(factor).clear_denoms(convert=True)[1].primitive()[1]
    assert normalized.degree() == 48 and int(normalized.LC()) % 101 == expected
    reduced = Poly(normalized.as_expr(), v, modulus=101)
    assert reduced.degree() == 48
    out.append(reduced)
    print(f"R0,R{j}: exact degree {raw.degree()} / {factor.degree()} -> "
          f"{normalized.degree()}, leading residue {expected} mod 101", flush=True)

assert out[0].gcd(out[1]).as_expr() == 1
print("PASS: the two quotients have gcd one mod 101", flush=True)
