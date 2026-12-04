"""Exact factor for the genuine grade-four Newton event."""
from sympy import symbols, Rational, expand, cancel
x,u,A = symbols("x u A")
B = 2*x*A/3
M = x*x*A/2
h = B-u*A
ell = M-u*B
assert expand((x/3+u)*(x/2-2*u/3)-(2*u/3)*(2*x/3-u)-x*(x-u)/6)==0
tau = B/(2*h)
assert cancel(tau.subs(u,x)) == -1
assert cancel(((3*tau-1)*ell-u*B)*h-x*x*A*A*(x-u)/6) == 0
z = symbols("z")
alpha1 = 2/(x-2*z)
assert cancel((1+z*alpha1)/2-x/(2*(x-2*z))) == 0
print("Exact grade-four event factor and normalized coefficients verified.")
