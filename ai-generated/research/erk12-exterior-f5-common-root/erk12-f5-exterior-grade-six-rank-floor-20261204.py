#!/usr/bin/env python3
"""Original short size-six primitive cannot share the scored F5 rank-one line."""
import sympy as s

b,x,u=s.symbols('b x u')
def K(z):return z*(z-1)
def Q(z):return K(z)**2
def dQ(z):return 2*K(z)*(2*z-1)
def J(f,z):return s.integrate(f,(u,z,1))
# Signed primitive error at the second receiver after subtracting its
# compulsory first-receiver coefficient times L. The rough clock cancels.
def remaining(f):
    second=-(x-b)*Q(x)*f.subs(u,b)/Q(b)-J(f,x)
    ratio=Q(x)*(1-(x-b)*dQ(b)/Q(b))/Q(b)
    return s.factor(second+J(f,b)*ratio)
def check(f,expected):
    assert s.factor(remaining(f)-expected)==0
check(K(u),(x-b)**2*(x-1)**2*(2*b*x+b+2*x)/(6*b**3))
xx=-b/(2*(1+b))
assert all(s.factor(remaining(K(u)*u**i).subs(x,xx))==0 for i in range(3))
extra=remaining(K(u)*u**3)
assert s.factor(extra.subs(x,xx)-b**4*(2*b+3)**2*(3*b+2)**2/(384*(b+1)**6))==0
assert s.factor(xx.subs(b,-s.Rational(3,2))+s.Rational(3,2))==0
assert s.factor(xx.subs(b,-s.Rational(2,3))-1)==0
print("The first two scored honest sites already force an independent size-six short primitive.")
