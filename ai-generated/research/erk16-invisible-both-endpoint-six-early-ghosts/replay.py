#!/usr/bin/env python3
"""Exact characteristic-zero six-ghost elimination and normalized stop gcd."""
from sympy import Poly, Rational as Q, Symbol, factor_list, gcd, groebner, integrate, rem, symbols

x, u, v, m, n = symbols("x u v m n")
R = (
    x**4 + v*x**3 + u*x**2
    + (-6*u/5 - 6*v/5 - Q(8,7))*x
    + 3*u/10 + 2*v/5 + Q(3,7)
)
def primitive(f, end=x):
    return integrate(f, (x, 0, end))
I1, I2 = (primitive(x**j*R) for j in (1, 2))
assert I1.subs(x, 1).expand() == I2.subs(x, 1).expand() == 0
equations = Poly(rem(I2-(m*x+n)*I1, R, x), x).all_coeffs()
G = groebner(equations, m,n,u,v, domain="QQ", order="grevlex")
assert G.is_zero_dimensional
G = G.fglm("lex")
assert len(G.polys) == 5
projected = Poly(G.polys[-1].as_expr(),v)
assert projected.degree() == 18
factors = factor_list(projected)[1]
assert all(p.degree() == 1 for p, power in factors)
vr = sorted(-p.nth(0)/p.nth(1) for p, power in factors)
expected = {
    Q(-20,9): Q(5,3), Q(-5,2): Q(15,7), Q(-20,7): Q(20,7),
    Q(-15,8): Q(15,14), Q(-15,7): Q(10,7), Q(-10,7): Q(10,21),
}
assert vr == sorted(expected)
survivors = []
for vv in vr:
    u_constraints = [Poly(g.as_expr().subs(v,vv),u) for g in G.polys
                     if not (g.as_expr().free_symbols & {m,n})]
    common = u_constraints[0]
    for p in u_constraints[1:]:
        common = common.gcd(p)
    assert common.degree() > 0
    assert common.monic() == Poly((u-expected[vv])**common.degree(),u)
    r = R.subs({v: vv,u: expected[vv]}).expand()
    if r.subs(x,0)*r.subs(x,1) != 0:
        survivors.append(r)
R0 = 126*x**4-280*x**3+210*x**2-60*x+5
assert survivors == [R0/126]
assert [primitive(x**j*R0,1) for j in (1,2,3)] == [0,0,0]
s = Symbol("s")
S0 = primitive(x*(x-1)*R0,s)
S1 = primitive(x*(x-1)*(x-s)*R0,s)
assert Poly(gcd(S0,S1),s).monic() == Poly(s**2*(s-1)**2,s,domain="QQ")
print("Exact degree-18 Gröbner projection: six coefficient pairs, one pair with nonzero endpoint values.")
print("The surviving Jacobi quartic has three zero first-receiver stops.")
print("The exact second-receiver polynomial gcd is s^2*(s-1)^2; no admissible s survives.")
