#!/usr/bin/env python3
"""Exact algebra on the three original wider-W9 marks."""
from sympy import Poly, cancel, expand, symbols

x,a,b,c,k,delta,tau,w,b1=symbols("x a b c k delta tau w b1")
v=a*x**2+b*x+c
b0=-k*a
v2=((x-c)*v-(b+1)*w)/a
b2=((x-c)*b0-(b+1)*b1)/a
f0=(tau-v)*delta+b0
f1=(x*tau-w)*delta+b1
f2=tau*(x*x*delta+k)-v2*delta+b2
assert expand(a*f2-(x-c)*f0+(b+1)*f1-tau*tau*delta+tau*f0)==0
assert cancel((v*f1).subs({tau:0,delta:b0/v})-(b1*v-b0*w))==0

p1,p2,p3,m1,z0,w0,w1,w2,w3=symbols("p1 p2 p3 m1 z0 w0 w1 w2 w3")
Y=x
p=Y*(k*Y**3+p3*Y**2+p2*Y+p1)
J=lambda f:Poly(f,Y).integrate().as_expr()
w=w3*Y**3+w2*Y**2+w1*Y+w0
m2,m3,m4,m5=symbols("m2 m3 m4 m5")
m=Y*(Y**5+m5*Y**4+m4*Y**3+m3*Y**2+m2*Y+m1)
true_b1=-k*w3*Y+z0
raw0=J(p)-p*v-b0*m
raw1=J(Y*p)-p*w-true_b1*m
assert Poly(raw0,Y).nth(6)==0 and Poly(raw1,Y).nth(7)==0
assert Poly(true_b1*v-b0*w,Y).nth(3)==0
theta0=Poly(true_b1*v-b0*w,Y).nth(0)
assert expand(m1*theta0-(w0*Poly(raw0,Y).nth(1)-c*Poly(raw1,Y).nth(1)))==0
print("Exact three-mark combination is self^2 times the true height difference, modulo the first original mark.")
print("At zero self the true contact factor has degree at most two, with the origin as a root.")
