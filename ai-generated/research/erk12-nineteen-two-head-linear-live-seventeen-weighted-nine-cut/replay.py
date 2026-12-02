"""Exact arithmetic for the genuine order-nine exceptional density test."""

import sympy as s

y,x,P=s.symbols("y x P")
G=2-3*x
k=G/x**3
psi=-k
rho0=y*(y-1)*(y-x)
rho1=y*((1+k*x)*y-(1+k*x*x))


def zero(z):
    assert s.cancel(z)==0


def J(z):
    v=s.integrate(z,y)
    return v-v.subs(y,0)


def I(z):
    return ((x-P)*z.subs(y,1)+(P-1)*psi*z.subs(y,x))/(x-1)


for z in (rho0,rho1):
    zero(z.subs(y,1)+k*z.subs(y,x))
a,b=J(rho0),J(rho1)
zero(a.subs(y,P)*I(b)-b.subs(y,P)*I(a)
     +P*P*(x-P)*(P-1)**2*(x-1)/(4*x))
zero(2*(1/x-s.Rational(3,2))/x**2-k)
print("exact charge ratio, both real weighted density tests and nonzero cross")
