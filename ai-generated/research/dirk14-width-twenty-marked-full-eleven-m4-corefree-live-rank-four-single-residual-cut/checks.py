#!/usr/bin/env python3
"""Arbitrary dead-fourth two-probe common-root guard in exact rational arithmetic."""
import sys
import sympy as s

mode = sys.argv[1] if len(sys.argv) > 1 else "standard"
assert mode in ("standard", "direct")
x, e = s.symbols("x e")
z = 84*e-7
u2 = (12-156*e)/z
u1 = (84*e-6)/z
u0 = (4-60*e)/(5*z)
U = x**3+u2*x**2+u1*x+u0
V = (x-1)*U
mu = [s.Rational(1,j+2)-e for j in range(6)]
N = s.cancel(mu[0]*x**2+(mu[1]+u2*mu[0])*x+mu[2]+u2*mu[1]+u1*mu[0])
J = lambda p:s.Poly(s.cancel(p),x).integrate().as_expr()
K=s.QQ.frac_field(e)
P=lambda f:s.Poly(f,x,domain=K)
def rem(f):
    if mode=="standard":
        return s.rem(f,U,x)
    a=P(f)
    while not a.is_zero and a.degree()>=3:
        a=a-P(a.LC()*x**(a.degree()-3))*P(U)
    return a.as_expr()
r, R=[rem(s.cancel(N*J(f)/x)) for f in (x*V,x**2*V)]
expect_r=-(3600*e**2*x-3600*e**2-480*e*x+450*e+15*x-14)/(220500*(12*e-1)**2)
expect_R=-(43200*e**2*x**2-50400*e**2*x+7200*e**2-5760*e*x**2+6330*e*x-870*e+180*x**2-195*x+26)/(1543500*(12*e-1)**2)
assert s.cancel(r-expect_r)==0 and s.cancel(R-expect_R)==0
if mode=="standard":
    res=s.resultant(r,R,x)
else:
    a,b=P(r).all_coeffs()
    c,d,f=P(R).all_coeffs()
    res=c*b*b-d*a*b+f*a*a
expected=-(15*e-1)**2*(20*e-1)/(416918643750000*(12*e-1)**5)
assert s.cancel(res-expected)==0
assert s.cancel(r.subs(e,s.Rational(1,20))-s.Rational(1,70560))==0
print("Dead fourth: primitive resultant has only potential additional root eta=1/20, with nonzero constant first multiplier 1/70560.")
