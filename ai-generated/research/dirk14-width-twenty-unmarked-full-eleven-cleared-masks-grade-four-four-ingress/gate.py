#!/usr/bin/env python3
"""Two exact exterior-head primitive tests, and fixed fourth-pivot determinant."""
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
if mode=="fast":
    for z,y in [(Q(2),Q(3)),(Q(-2),Q(1)),(Q(1),Q(2)),(Q(3),Q(5))]:
        t= y**4/4-(y+z)*y**3/3+y*z*y*y/2
        u= y**5/5-(y+z)*y**4/4+y*z*y**3/3
        assert t==-y**3*(y-2*z)/12 and u==-y**4*(3*y-5*z)/60
        assert t or u
    for x in map(Q,range(-4,6)):
        v=(x-1)*(x*x-x+Q(1,5))
        p1=(x-1)/10;p2=(x-1)*(5*x-1)/30
        r0=-Q(1,10);r1=-(5*x-3)/15
        assert x*x*v*(r0*p2-r1*p1)==x*x*(x-1)**3*(5*x*x-5*x+1)/300
elif mode=="direct":
    import sympy as s
    x,z,y=s.symbols("x z y")
    assert s.expand(s.integrate(x*(x-z)*(x-y),(x,0,y))+y**3*(y-2*z)/12)==0
    assert s.expand(s.integrate(x*x*(x-z)*(x-y),(x,0,y))+y**4*(3*y-5*z)/60)==0
    v=(x-1)*(x*x-x+s.Rational(1,5)); dv=s.diff(v,x)
    a=s.cancel(s.integrate(x*v,x)/x**2)
    b=s.cancel(s.integrate(x*x*v,x)/x**2)
    p1=s.rem(a*s.invert(dv,v),v,x); p2=s.rem(b*s.invert(dv,v),v,x)
    r0=s.cancel((a-p1*dv)/v); r1=s.cancel((b-p2*dv)/v)
    assert s.factor(x*x*v*(r0*p2-r1*p1))==x*x*(x-1)**3*(5*x*x-5*x+1)/300
else:
    raise AssertionError(mode)
print("Zero second exterior head requires simultaneously y=2z and 3y=5z.")
print("Restricted grade-three four-knot fourth determinant: x^2(x-1)^3(5x^2-5x+1)/300.")
