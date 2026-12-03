#!/usr/bin/env python3
"""Exact corrected-silent first5 nonzero-old3 literal chronology."""
import sympy as s

X, a, b, z = s.symbols("X a b z")
R = s.Rational
F = s.factor
h = lambda x: 10*x*x-12*x+3
L = -a*a/(2*h(a))
D = lambda x: L*h(x)
m1 = lambda x: D(x)+s.sympify(x)**2/2
rho_b = (a*m1(b)-b**3/3)/D(b)
rho = 2*X/3+(rho_b-2*b/3)*(X-a)/(b-a)
ell = -a*m1(b)/(2*(b-a)*D(b))
m2 = lambda x: x**3/3+rho.subs(X,x)*D(x)
u = (b*m1(X)-m2(X))/(a*(b-a))
v = (m2(X)-a*m1(X))/(b*(b-a))
G = (340*a*a*b*b-240*a*a*b+45*a*a-240*a*b*b+174*a*b-36*a
     +45*b*b-36*b+9)
M4 = 2*G*z-3*(10*a*b-3)*(4*a*b-a-b)
G4 = u*D(a)+v*D(b)-ell*(X-a)*D(X)
assert F(G4-a*(a-X)*(b-X)*M4.subs(z,X)/(4*b*h(a)**2*h(b)))==0
K = (X-a)*(X-b)*(X-z)
J = lambda f, x: s.integrate(f,(X,0,x))
K5 = 9-12*(a+b+z)+18*(a*b+a*z+b*z)-32*a*b*z
assert F(36*(J(K,1)-K.subs(X,0)/9)-K5)==0
assert F(2*G*K5-s.diff(K5,z)*M4-6*h(a)*h(b)*(14*a*b-6*a-6*b+3))==0
bb = 3*(2*a-1)/(2*(7*a-3))
assert F(G.subs(b,bb)-9*h(a)**2/(4*(7*a-3)**2))==0
assert F(M4.subs({b:bb,z:1}))==0
q = R(3,4)
D1 = D(1)
K = K.subs(z,1)
old0 = F((J(D(X),q)+27*D1/512)/D(0))
assert old0==R(57,512)
assert F((J(K,q)-old0*K.subs(X,0)).subs(b,bb)+9*h(a)/(1024*(7*a-3)))==0

rho, ell, u, v = [F(f.subs(b,bb)) for f in (rho,ell,u,v)]
b = bb
m2 = lambda x: s.sympify(x)**3/3+rho.subs(X,x)*D(x)
u4,v4 = u.subs(X,1),v.subs(X,1)
B = F(s.interpolate([(a,a*a/2),(b,F((a*a*m1(b)-b**4/4)/D(b))),
                   (1,F((u4*a**3+v4*b**3-R(1,4))/D1))],X))
T = F(s.interpolate([(a,0),(b,F(m1(b)*D(a)/D(b))),
                   (1,F((u4*a*D(a)+v4*b*D(b))/D1))],X))
m3 = X**4/4+B*D(X)
zero = X-(m3-(a+b+1)*m2(X)+(a*b+a+b)*m1(X))/(a*b)
R6 = F(L*(10*m3-22*m2(X)+15*m1(X)-3*X)+D(0)*zero-D(X)*(T-ell*(X-a)))
H = (a-X)*(4*X-3)*(14*a*X-6*X-6*a+3)
assert F(R6-a*(X-1)*H/(8*(2*a-1)*h(a)))==0

assert F(J(X*(X-1)*D(X),X)-L*X**2*(X-1)**2*(4*X-3)/2)==0
V = s.interpolate([(x,x*x*(x-1)/(2*h(x))) for x in (a,b)],X)
assert F(X**2*(X-1)/2-h(X)*V+H/(4*h(a)))==0
K = (X-a)*(X-b)*(X-1)
assert F(-J(X*K,1)+h(a)/(120*(7*a-3)))==0
print("literal first5; actual clocks 4=5, 6=7, final dirty8; one-parameter prefix")
