#!/usr/bin/env python3
"""Exact original low helper closure, including poles and shared ranks."""
from sympy import Rational, cancel, factor, integrate, symbols
Y,u,v,y,b,a,h=symbols("Y u v y b a h")
J=lambda p,z:integrate(p,(Y,0,z))

f=Y*(Y-a)
assert J(f,a)==-a**3/6
M=(Y-b)*f
assert cancel(J(M,a)-a**3*(2*b-a)/12)==0
assert cancel(J(M,b).subs(a,2*b)-b**4/4)==0
assert cancel(J(Y*M,a).subs(a,2*b)+4*b**5/15)==0
assert cancel(J(f,a).subs(a,2*b)+4*b**3/3)==0
k=(Y-y)*f
assert cancel(((b-y)*J((Y-b)*k,y)-b**2*J(k,y)/5).subs(a,2*b)-
              y**3*(y-2*b)**3/20)==0
print("Live completed-pair ingress: original cubic, zero-pool polar and strict next fresh factor.")

Q=Y**2*Rational(3,2)*u-Y*u*u/2
E=Y**3-Q
assert factor(E)==Y*(-2*Y+u)*(-Y+u)/2
assert cancel(J(E,y)-y**2*(y-u)**2/4)==0
assert cancel(J(E,u/2)-u**4/64)==0
f=Y*(Y-b)*(Y-u)
assert cancel(J(f,u)-u**3*(2*b-u)/12)==0
omega=J(Y*f,u)/J(f,u)
assert cancel(omega-u*(5*b-3*u)/(5*(2*b-u)))==0
c=y*(y-u)/(2*(2*y-u))
assert cancel(J(E,y)-c*E.subs(Y,y))==0
assert cancel(c*(y-omega)*f.subs(Y,y)-J(Y*f,y)+omega*J(f,y)-
              y**3*(y-u)**3/(10*(2*y-u)))==0
print("Both-pending four-donor ingress: actual quadratic, guarded u/2 pole and strict next factor.")

f=Y*(Y-u)*(Y-v)
assert cancel(J(f,u)*J(Y*f,v)-J(f,v)*J(Y*f,u)-u**3*v**3*(u-v)**3/120)==0
print("The two distinct settled live sites have a strict original two-primitive determinant.")
