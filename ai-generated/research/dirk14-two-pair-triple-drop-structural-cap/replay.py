#!/usr/bin/env python3
"""Exact structural coefficient identities for the triple-cubic-drop cap."""
from sympy import Poly,QQ,Rational as Q,cancel,expand,symbols
Y,k,p1,p2,p3,b,c,A,B,C,l,d,nu=symbols("Y k p1 p2 p3 b c A B C l d nu")
m1,m2,m3,m4=symbols("m1 m2 m3 m4")
M=Y*(Y**4+m4*Y**3+m3*Y**2+m2*Y+m1)
p=Y*(k*Y**3+p3*Y**2+p2*Y+p1)
V=b*Y+c;W=A*Y**2+B*Y+C
B0=k*(Q(1,5)-b);B1=l*Y+d
J=lambda f:Poly(f,Y).integrate().as_expr()
F0=J(p)-p*V-B0*M
F1=J(Y*p)-p*W-B1*M
assert expand(B0*J(M)-(Y-c)*J(p)+(b+1)*J(Y*p)+J(F0))==0
assert expand(B0*J(J(M))+V*J(J(p))-(2*b+1)*J(J(J(p)))+J(J(F0)))==0
r2=Y**2*p-(k*Y+nu)*M
z=(7*k/10)*J(Y**2*p)+(k*c+nu*(b+1))*J(Y*p)+(nu*c-nu*Y-k*Y**2/2)*J(p)
assert expand(B0*J(r2)-z-J((k*Y+nu)*F0))==0
z=(1+A)*J(Y**2*p)-(Y-B)*J(Y*p)+C*J(p)+B1*J(M)-l*J(J(M))+J(F1)
assert expand(z)==0
T=symbols("T")
K2=((b+1)*A-b)/B0
JM2=(-b*(b-A)+(2*b+1)*(T+b-2*A)/2)/B0
pad=(1+A)*T-A-l*(K2+JM2)
assert cancel(pad-((1+A)*T-A-l/B0*((2*b+1)*T-b)/2))==0
assert cancel(pad.subs({T:5*b/7,l:k*(Q(1,6)-A)})-(5*b-6*A)/6)==0
theta=Poly(B1*V-B0*W,Y)
assert expand(theta.nth(2).subs(l,k*(Q(1,6)-A))-k*(b/6-A/5))==0
assert expand(m1*theta.nth(0)-(C*Poly(F0,Y).nth(1)-c*Poly(F1,Y).nth(1)))==0
assert cancel((k*(Q(1,6)-A)/B0).subs(A,5*b/6)-Q(5,6))==0
print("Exact top-coefficient transfer forces A=5b/6, so the true contact factor has degree at most one and zero constant.")

s,t=symbols("s t")
F=QQ.frac_field(s,t)
x=Poly(Y,Y,domain=F)
h=x*(x*x-1)*(x*x-s*x+t)
u=x**3
mi=u.invert(h.exquo(x))
kk=(-h.integrate().exquo(x)*mi).rem(h.exquo(x))
r=(x**6).rem(h)
uu=(r.integrate().exquo(x)*mi).rem(h.exquo(x))
assert cancel(kk.nth(3)-s/(6*t))==0
assert cancel(uu.nth(3)-(s*s+2*t)/(6*t))==0
assert uu.nth(3).subs(s,0)==Q(1,3)
print("The live monomial pivot also fails the true third cubic, with U3=1/3 after the scalar cubic drop.")
