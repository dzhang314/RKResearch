#!/usr/bin/env python3
"""Independent exact interpolation and genuine opposite-D fourth rank guards."""
from sympy import Poly, QQ, Rational as Q, cancel, gcd, interpolate, symbols
u,y=symbols("u y")
k=1+2*u-u*u
d=-2+u+4*u*u-u**3
c=4*u**3-12*u*u+3*u+2
q=-k*c/d
T=interpolate([(0,Q(1,2)),(u,k/2),(2*u,q/2)],y)
from sympy import integrate
j=integrate(T,y)
j-=j.subs(y,-1)
a0=cancel(2*j.subs(y,0))
a1=cancel((2*j.subs(y,u)/k-a0)/u)
f=(u-2)*(4*u*u+u-2)
q1=u**5-6*u**4+8*u**3+8*u*u-3*u-2
assert cancel(a0-1-f/(3*d))==0
assert cancel(a1-q1/(3*k*d))==0
assert cancel((a0+2*u*a1)*q/2-j.subs(y,2*u))==0
assert gcd(f,q1)==1
C=2*u**3-8*u*u+u+2
P=u**5-9*u**4+14*u**3+16*u*u-6*u-4
as_poly=lambda t: Poly(t,u,domain=QQ).monic()
at_rank=cancel((j-T).subs(y,(1-a0)/a1))
num,den=at_rank.as_numer_denom()
assert as_poly(num)==as_poly(u**3*(u-2)**2*(u-1)**3*(4*u*u+u-2)*C*P)
assert as_poly(den)==as_poly(d*q1**3)
assert cancel(u*q1+k*f-(u-1)*P)==0
assert cancel(2*u*q1+k*f+d*C)==0
print("exact fourth primitive, rank denominators, and forbidden role factors verified")
