"""Exact ordinary-polynomial and primitive-coefficient replay (SymPy)."""
import sympy as s

X, t = s.symbols("X t", nonzero=True)
xi = 2*t
P = X*(X-t)*(X-xi)
U = X**2*(X-xi)**2/4
J = lambda f: s.integrate(f, (X, 0, X))
eq = lambda x, y: s.cancel(x-y) == 0
assert eq(J(P), U)

# Primitives of Y^j B, j=1,2,3: separately check scalar and g coefficients.
gcoeff = [None, 2, 4*t/3, 2*t**2-t*X]
a = s.Poly(P, X)
assert eq(sum(a.nth(i)*gcoeff[i] for i in range(1,4)), -t*(X-xi))
assert eq((X-t)*P/t**2 - 4*U/t**2, X*(X-xi))
assert eq((-4/t**2)*(-t*(X-xi)), (X-xi)*4/t)
assert eq((-1-4)/t**2, -5/t**2)
sign = s.factor(J(X*(X-xi)) - (X-t)*U/t**2)
assert eq(sign, -X**3*(3*X**2-15*t*X+20*t**2)/(12*t**2))
discr = s.discriminant(3*X**2 - 15*t*X + 20*t**2, X)
assert eq(discr,-15*t**2)
print("paired primitive:", s.factor(U))
print("new feature coefficient:", s.factor(-t*(X-xi)))
print("two-model difference:", sign)
print("quadratic discriminant:", discr)
