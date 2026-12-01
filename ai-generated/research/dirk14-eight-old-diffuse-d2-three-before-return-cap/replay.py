"""Check the elementary polynomial identities in the after-three return cap."""
from sympy import Poly, Rational, expand, symbols

t, r, z, x = symbols("t r z x")
a, b, gamma, f, g, k = symbols("a b gamma f g k")
u1, u2, v1, v2, a0, delta = symbols("u1 u2 v1 v2 a0 delta")


def integer_zero(e):
    assert expand(e) == 0


def prim(poly):
    return sum(c*t**(i+1)/(i+1) for (i,), c in Poly(poly, t).terms())


C = t*(t-1)*(t-r)*(t-z)
L = a*t+b*t**2+gamma*t**3
F = f+g*t
L1 = t*L-gamma*C
assert Poly(L1, t).degree() <= 3
Q = prim(L)+L*F-k*C
integer_zero(
    (1-g)*prim(L1)-(t+f)*prim(L)+(k+(1-g)*gamma)*prim(C)+prim(Q)
)
G, M = u1*t+u2*t*t, v1*t+v2*t*t
P = (1-g)*M+(t+f)*F+(k+(1-g)*gamma)*G
assert Poly(P, t).degree() <= 2
assert P.subs(t, 0) == f*f
assert Poly(Q.subs(f, 0), t).nth(1) == k*r*z
for m, c in enumerate([a, b, gamma], 1):
    integer_zero(Poly(Q.subs({f: 0, k: 0}), t).nth(m+1)-c*(g+Rational(1, m+1)))
print("Exact first-mark quotient and integration-by-parts identity; returned origin forces an early monomial of degree 1, 2, or 3.")

for m in range(1, 4):
    p = []
    for j in [1, 2]:
        p.append(x**j*delta*a0-delta*x**(j+1)/(m+j+1))
    integer_zero(x*p[0]-p[1]+delta*x**3/Rational((m+2)*(m+3)))
    B = (t-1)*(t-r)*(t-z)
    scalar = t**(m+1)*B**2
    assert Poly(scalar, t).degree() == m+7 <= 10
    assert all(scalar.subs(t, u) == 0 for u in [0, 1, r, z])
print("Exact incompatible first-deviation taps; the final BP7 test is a degree-at-most-ten squared scalar integrand.")
