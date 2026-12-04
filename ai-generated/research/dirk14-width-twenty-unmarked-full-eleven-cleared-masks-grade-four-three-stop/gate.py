#!/usr/bin/env python3
"""Exact three-class second-pivot and split-clock identities."""
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
if mode=="fast":
    for t in map(Q,range(-4,6)):
        p=t*t-t+Q(1,6)
        j=t*(t-1)*(2*t-1)/6
        jj=t*t*(t-1)**2/12
        jx=t*(t-1)**2*(3*t-2)/12
        assert jj*(t-1)*p-jx*j==t*t*(t-1)**4/72
    for b in map(Q,range(-3,5)):
        a=3*b
        v=a**3/3-(a+b)*a*a/2+a*a*b
        assert v==a*a*(3*b-a)/6
        if b: assert a*b!=(a+b)**2/6
elif mode=="direct":
    import sympy as s
    x,a,b=s.symbols("x a b")
    p=x*x-x+s.Rational(1,6)
    j=s.integrate(p,x)
    jj=s.integrate(j,x)
    jx=s.integrate((x-1)*p,x)
    assert s.factor(jj*(x-1)*p-jx*j)==x*x*(x-1)**4/72
    assert s.expand(s.integrate((x-a)*(x-b),(x,0,a))-a*a*(3*b-a)/6)==0
    assert s.factor((a*b-(a+b)**2/6).subs(a,3*b))==b*b/3
else:
    raise AssertionError(mode)
print("Distinct mask clocks: exact second-pivot normalized determinant t^2(t-1)^4/72.")
print("Split clock: JP(a)=a^2(3b-a)/6, incompatible with the required Legendre product.")
