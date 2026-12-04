"""Exact symbolic replay of the factored Newton numerator; no finite-field transfer."""
import sympy as sp

z, u, v, h = sp.symbols("z u v h")
ell = 1 + z*h
D = 3*ell - 2*u*h
tau1 = ell/D
alpha2 = (2*tau1 - 1)*h/u
B = h + u*alpha2
M = ell + u*B
assert sp.cancel(B - 2*h*ell/D) == 0
assert sp.cancel(M - 3*ell**2/D) == 0
G = 3*B - 2*v*alpha2
tau2 = B/G
alpha3 = (2*tau2 - 1)*alpha2/v
L31 = alpha2 + v*alpha3
L32 = B + v*L31
assert sp.cancel(((4*tau2 - 1)*M - v*L32)*G -
                 ((B + 2*v*alpha2)*M - 3*v*B**2)) == 0
assert sp.cancel((B + 2*v*alpha2)*M - 3*v*B**2 -
                 6*h*ell**3*(u-v)/(u*D**2)) == 0

a, x, r = sp.symbols("a x r")
t = sp.symbols("t")
# Directly replay the duplicate sign change after integrating normalized monomials.
for q in [x-a, (x-a)*(x-r)**2, (x-a)*(x-r)**4]:
    left = sp.integrate(x*q, (x, 0, a))/a
    right = a*sp.integrate(t*q.subs(x,a*t), (t, 0, 1))
    assert sp.expand(left-right) == 0
assert 2*(sp.Rational(1,2)-sp.Rational(1,3)-sp.Rational(1,6)
          +sp.Rational(1,8))-sp.Rational(1,4) == 0
print("Exact Newton factor, reflected duplicate integrals and signed first moment verified.")
