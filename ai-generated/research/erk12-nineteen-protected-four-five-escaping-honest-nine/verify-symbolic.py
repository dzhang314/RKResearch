#!/usr/bin/env python3
"""Replay the original compensated quartic and the two zero-clock guards."""
import sympy as s

S,z,v,rho,Delta=s.symbols("S z v rho Delta")
H=S**2*(2-S)
M=(z-2)*(v+z**2*(z-2))/(4*S*(S-1)*(S-2))
B=(z**3-v)/3-(z**2-v)/2-(S**2-S)*M
U=(z**2-v)/2-B-S*M
V0=(1-z)*v-U+(S-2)*H*M
V1=V0+(S-2)*rho*Delta
R=U+8*B+S**4*M-z**5/5+V1/5-(z**2+z-3)*v/5
assert s.cancel(5*R-((S-2)*rho*Delta-(z-S)*(z-2)*(v+z**2*(z-2))))==0

X,x,a,b=s.symbols("X x a b")
D=X*(X-1)*(X-2)*(X-S)
f=s.cancel(60*s.integrate(D,(X,0,x))/x**2)
g=s.cancel(60*s.integrate(X*D,(X,0,x))/x**3)
r0=s.resultant(s.cancel(b**3*f.subs(x,2*a/b)),s.cancel(b**3*g.subs(x,2*a/b)),S)
assert s.expand(r0+8*a*b*(24*a**4-120*a**3*b+225*a**2*b**2-180*a*b**3+50*b**4))==0
r1=s.resultant(s.cancel(a*f.subs(S,b*x/a)/x),s.cancel(a*g.subs(S,b*x/a)/x),x)
assert s.expand(r1+10*(2*a**4+12*a**3*b-105*a**2*b**2+180*a*b**3-90*b**4))==0

P0,p=s.symbols("P0 p")
I0=s.integrate((X-p)*(X-b)*(X-p/2),(X,0,a))
I1=s.integrate(X*(X-p)*(X-b)*(X-p/2),(X,0,a))
I2=s.integrate(X**2*(X-p)*(X-b)*(X-p/2),(X,0,a))
M0,M1=s.symbols("M0 M1")
E=I2*(p*(M0+p*M1)/2+P0*I0)-P0*I1**2
assert s.Poly(E,p).degree()==4
H0=X**2*(X-p)**2
C=s.cancel(60*((a+b)*s.integrate(H0,(X,0,a))-2*s.integrate(X*H0,(X,0,a)))/a**3)
assert s.expand(C-(a*a*(12*b-8*a)+a*(18*a-30*b)*p+(20*b-10*a)*p*p))==0
print("Exact original row-8 residual, both zero-clock factors, centroid and degree-four budget.")
