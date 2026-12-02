#!/usr/bin/env python3
"""Independent exact, arithmetic-only replay of new local scalar identities."""
import sympy as s

x = s.symbols("x")
J = {j: s.Poly(s.jacobi(j, 1, 1, 2*x-1), x).monic().as_expr() for j in range(3, 7)}
D = 1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
assert s.expand(D-429*J[6]) == 0
assert s.expand(x*J[4]-J[5]-J[4]/2-s.Rational(2,33)*J[3]) == 0
assert s.expand(x*J[5]-J[6]-J[5]/2-s.Rational(35,572)*J[4]) == 0
assert s.gcd(D,J[5]) == 1
# The second true shift, not a payment beyond grade ten, kills the remaining J5.
a,b = s.symbols("a b")
basis = [J[i] for i in [3,4,5]]
u0,u1,u2 = s.symbols("u0 u1 u2")
def jacobi_coords(f):
    eq = s.Poly(s.rem(f,D,x)-sum(u*j for u,j in zip([u0,u1,u2],basis)),x)
    return s.solve(eq.all_coeffs(),[u0,u1,u2],dict=True)
assert jacobi_coords(a*x*J[4]+b*x*J[5])[0][u0] == 2*a/33
assert jacobi_coords(b*x*J[5])[0][u1] == 35*b/572

e,p,beta,v,g,pu,T,H,B,Z = s.symbols("e p beta v g pu T H B Z", nonzero=True)
b_rho = beta+B*g/p
bw_rho = B*g
qw_rho = p*g
assert s.expand(v*(bw_rho-p*b_rho)+Z*(qw_rho-p*g)) == -p*beta*v
# Masked late option is forced to cancel on the whole pair, not only on the late row.
r,ell,dcoeff = s.symbols("r ell dcoeff")
pair = [(ell-dcoeff*Z)*r, -(ell-dcoeff*Z)*r]
assert s.expand(sum(pair)) == 0
# One early unmasked physical amplitude; B0=B/PT, so Gamma=PU*(R4+B*V/P).
Gamma = pu*(Z+B*v/p)
tap = b_rho*v+g*Z
assert s.expand(tap-beta*v-g*Gamma/pu) == 0
N = T*(1-p/e)
M = H*(1-p/e)
assert s.expand(M*T-N*H) == 0
assert s.expand((e-p)*tap+p*beta*v-((e-p)*g*Gamma/pu+e*beta*v)) == 0
# This exact final contact is the same whether all unmasked stages are late,
# or a single earlier physical row carries the entire local reverse read.
res = s.solve((e-p)*tap+p*beta*v,Z)[0]
assert s.cancel((g*N*Gamma+pu*beta*v*T).subs(Z,res)) == 0
late = s.solve(tap,Z)[0]
assert s.cancel((g*T*Gamma+pu*beta*v*T).subs(Z,late)) == 0
print("Exact rational Jacobi shifts and both signed physical pole contacts passed.")
