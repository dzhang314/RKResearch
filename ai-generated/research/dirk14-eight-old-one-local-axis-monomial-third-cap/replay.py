"""Exact separated monomial ratios and third scalar primitive remainder."""
from sympy import Poly, Rational, expand, rem, symbols

t, r, z = symbols("t r z")
targets=[-(r-1)*(r*r-r+1), -(r-1)*(r+1), -3*(r-1)]
for m,g in enumerate(targets,1):
    assert expand(r**(3-m)*(2-r)-(2*r-1)-g)==0
assert expand(r*r-r+1-(r-Rational(1,2))**2)==Rational(3,4)
P=(t*t-1)*(t-z)
C=t*P
J=sum(a*t**(k+1)/(k+1) for (k,),a in Poly(C,t).terms())
assert expand(rem(expand(J/t**2),P,t)+z*t*t/20+2*t/15-3*z/10)==0
print("Only the separated square-height ratio r=-1 survives the second; its true affine third scalar requires z=0, a collision.")
