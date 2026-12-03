#!/usr/bin/env python3
"""Exact arithmetic identities used by the paid structural ingress."""
import sympy as s
x,t,u,h,S = s.symbols("x t u h S")
delta = 3*t-2*u
phi = lambda x: x*(2*x-3*t)/(4*t)
G = phi(x)*h - 3*(u-t)*S/(2*t)
T = x*h/2+2*G-S
r1 = T+S-(x*h/2+2*G)
r2 = t*T+u*S-(x**2*h/3+4*t*G/3)
r3 = t**2*T+u**2*S-(x**3*h/4+(t**2+t*(u-t)*(x-t)/delta)*G)
r4 = phi(t)*T+phi(u)*S-t*(x-t)*G/delta
assert s.cancel(r1)==s.cancel(r2)==0
assert s.cancel(r3-t*r4/2-3*(t-u)*(x-u)*S/4)==0
assert s.cancel(r4.subs(S,0)+x*(x-t)*(x-u)*h/(2*delta))==0
assert s.cancel(phi(t)*(u*h/2+2*phi(u)*h)+u*(u-t)*h/4)==0
assert s.cancel(t**2*(u*h/2+2*phi(u)*h)-u**3*h/4-t**2*phi(u)*h+u*(u-t)**2*h/4)==0
print("reverse one-site coefficient and causal two-node identities verified")
q=35*x**3-60*x**2+30*x-4
for j in range(3):
    assert s.integrate(x**(j+1)*q,(x,0,1))==0
primitive=lambda f:s.integrate(s.expand(f),x)
assert s.expand(primitive(x*(x-1)*q)-x**2*(x-1)**2*(5*x-2)*(7*x-6)/6)==0
assert s.expand(primitive(x**2*(x-1)*q)-x**3*(x-1)**2*(30*x**2-35*x+8)/6)==0
p=30*x**2-35*x+8
assert p.subs(x,s.Rational(2,5))==-s.Rational(6,5)
assert p.subs(x,s.Rational(6,7))==s.Rational(2,49)
print("cubic three-plus-two paid moment and factor identities verified")
