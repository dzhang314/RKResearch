"""Exact scalar identities used in the actual three-member timing proof."""
import sys
import sympy as s

mode = sys.argv[1] if len(sys.argv) > 1 else "standard"
assert mode in ("standard", "direct")
x, a, t = s.symbols("x a t")
z0, delta0 = s.symbols("z0 delta0")
def eq(lhs, rhs):
    assert s.cancel(lhs-rhs) == 0
def J(p, v):
    if mode == "standard":
        return s.integrate(s.Poly(p, x).as_expr(), (x, 0, v))
    p = s.Poly(p, x)
    return sum(coef * v**(i[0]+1)/s.Integer(i[0]+1)
               for i, coef in p.terms())
if mode == "standard":
    sol = s.solve([z0*a+delta0-s.Rational(1,2),
                   z0*a*a+delta0-s.Rational(1,3)], [z0, delta0])
    z, delta = sol[z0], sol[delta0]
else:
    z = -1/(6*a*(a-1))
    delta = s.Rational(1,2)-z*a
eq(z*a+delta, s.Rational(1,2))
eq(z*a*a+delta, s.Rational(1,3))
eq(z, -1/(6*a*(a-1)))
gamma = s.Rational(1,2)*a*(a-1)*(2*a-1)
eq(z*a**3+delta-s.Rational(1,4), gamma*z)
p = x*(x-1)*(x-s.Rational(1,2))
eq(J(p,1), 0)
eq(p.subs(x,a), gamma)
eq(p.subs(x,2), 3)
eq(J(x*(x-1)*(x-t),t),t**3*(2-t)/12)
tap, diag = s.symbols("tap diag")
if mode == "standard":
    sol = s.solve([tap+2*diag-2, tap+4*diag-s.Rational(8,3)], [tap,diag])
    tap, diag = sol[tap], sol[diag]
else:
    tap, diag = s.Rational(4,3), s.Rational(1,3)
eq(tap, s.Rational(4,3))
eq(diag, s.Rational(1,3))
for k in range(1,4):
    eq(tap+diag*2**k, s.Rational(2**(k+1),k+1))
eq(tap+diag*16-s.Rational(32,5),s.Rational(4,15))
eq(-J(x*(x-1)*(x-2)*(x-t),t), t**3*(3*t*t-15*t+20)/60)
assert s.discriminant(3*t*t-15*t+20,t)==-15
print("Verified triple mask-tap, reflected cubic cancellation, external-clock and fifth-defect identities.")
