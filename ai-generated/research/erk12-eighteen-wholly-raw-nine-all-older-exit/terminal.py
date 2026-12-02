#!/usr/bin/env python3
"""Exact coefficient, terminal, gcd, and fixed moment receipts."""
import sympy as s
X,z,b=s.symbols('X z beta')
F=s.Rational
T=lambda n:s.prod(b-k for k in range(2,n+1))
J=lambda p:s.integrate(p,X)
ell=lambda p:s.integrate(p,(X,0,1))
p=[1,2*T(2)/z,T(3)/z**2,T(4)/(6*z**3),T(5)/(120*z**4)]
P=sum(v*X**(i+1) for i,v in enumerate(p))
M=360*z**4+480*T(2)*z**3+180*T(3)*z*z+24*T(4)*z+T(5)
N=120*z**4+240*T(2)*z**3+120*T(3)*z*z+20*T(4)*z+T(5)
assert s.expand(720*z**4*ell(P)-M)==0
assert s.expand(120*z**4*P.subs(X,1)-N)==0
assert s.expand((X-z)*(5*P-X*s.diff(P,X))+4*z*P-b*(6*J(P)-X*P))==0
for b0,n in [(-1,3),(-2,2)]:
    g=s.Poly(s.gcd(M.subs(b,b0),N.subs(b,b0)),z).monic().as_expr()
    assert s.expand(g-(z-1)**n)==0
assert s.factor(M.subs(z,1))==(b+1)*(b+2)*(b+3)*(b+4)
for b0 in [-3,-4]:
    U=P.subs({z:1,b:b0})
    assert ell(X*U)==ell(X*X*U)==0
U=P.subs({z:1,b:-1})
assert s.factor(J(U))==X**2*(X-1)**4/2
U=P.subs({z:1,b:-2})
assert s.factor(U)==X*(X-1)**2*(7*X**2-6*X+1)
assert ell(X*U)==0
H=(5*U-X*s.diff(U,X))/6
assert H.subs(X,1)==0
m=[X-3*X**5,X*(X-3*X**5),J(X-3*X**5)]
assert s.Matrix([[s.Poly(v,X).nth(i) for i in range(7)] for v in m]).rank()==3
assert all(s.Poly(v,X).nth(4)==0 for v in m)
print('exact terminal recurrence, M/N moments and fixed gcds, both unit exits')
print('zero-clock rank three and surviving coefficient row')
