#!/usr/bin/env python3
"""Deterministic exact low-stage tap identities at width nineteen."""
import sympy as s

t, z, x, a = s.symbols("t z x a")
D = 3*t-2*z
alpha = t/D
theta = -alpha*(z-t)/2
B = t*(2*z-t)/6
G = x*x/4-(t+z)*x/3+t*z/2
H = z/2+(t-2*z)*x/(6*t)
left, right = B-theta*(x-t), alpha*(x-t)+(t+z)/3
assert s.cancel(left*H-right*G + alpha*(x-t)*(x-z)**2/4) == 0
assert s.cancel(left.subs(x,0)-t*z*(5*t-4*z)/(6*D)) == 0
assert s.cancel(right.subs(x,0)-z*(t-2*z)/(3*D)) == 0
assert s.cancel(left.subs(x,z)-t*z*(2*t-z)/(6*D)) == 0
assert s.cancel(right.subs(x,z)-2*z*(2*t-z)/(3*D)) == 0
assert s.expand(s.Matrix([[t,z],[t*t,z*z]]).det()-t*z*(z-t)) == 0

# Literal fifth coefficients with input clock x and read A_52=a.
# First two true scalar equations on donors 1,t,z after origin.
rhs = s.Matrix([x*x/2-a, x**3/3+(1-2*t/3)*a-a])
m = s.Matrix([[t,z],[t*t,z*z]])
A53, A54 = (m.inv()*rhs).applyfunc(s.cancel)
assert s.cancel(A54.subs({z:2*t,x:2*t})-(a+2*t*t)/(6*t)) == 0
assert s.cancel(A54.subs({z:2*t,x:2*t,a:0})-t/3) == 0

# Derive both fifth equations from the actual low polynomial donor relations.
Ac1 = x*x/2
Ac2 = x**3/3+(1-2*t/3)*a
Ac3 = (t+z)*Ac2-t*z*Ac1+(1-t)*(1-z)*a
Af = z*Ac1+(t-2*z)*Ac2/(2*t)-(z+(t-2*z)/(2*t))*a
assert s.cancel(Ac3-x**4/4-(1-t*t/2+theta*(x-t))*a - (left*a-x*x*G)) == 0
assert s.cancel(alpha*(x-t)*a-Af - (right*a-x*x*H)) == 0
print("actual fifth tap factor, all boundary coefficients and repeat tap verified")
