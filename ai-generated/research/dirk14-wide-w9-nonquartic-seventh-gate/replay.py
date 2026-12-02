#!/usr/bin/env python3
"""Symbolic degree and exact mark checks for the nonquartic seventh split."""
from sympy import Poly, cancel, expand, symbols
Y,a,b,c,k,w0,e,tau,W,B1=symbols("Y a b c k w0 e tau W B1")
V=a*Y**2+b*Y+c
B0=-k*a*(Y-w0)
V2=((Y-c)*V-(b+1)*W)/a
B2=((Y-c)*B0-(b+1)*B1)/a
F0=(tau-V)*e+B0
F1=(Y*tau-W)*e+B1
F2=tau*(Y**2*e+k*(Y-w0))-V2*e+B2
assert expand(a*F2-(Y-c)*F0+(b+1)*F1-tau*tau*e+tau*F0)==0
assert cancel((V*F1).subs({tau:0,e:B0/V})-(B1*V-B0*W))==0

p1,p2,p3,m1,m2,m3,m4,u0,u1,w0c,w1,w2,w3,K0,K1,K2,K3=symbols(
    "p1 p2 p3 m1 m2 m3 m4 u0 u1 w0c w1 w2 w3 K0 K1 K2 K3")
p=Y*(k*Y**3+p3*Y**2+p2*Y+p1)
M=Y*(Y**4+m4*Y**3+m3*Y**2+m2*Y+m1)
W=w3*Y**3+w2*Y**2+w1*Y+w0c
B1=-k*w3*Y**2+u1*Y+u0
L=K0+K1*Y+K2*Y**2+K3*Y**3
J=lambda f:Poly(f,Y).integrate().as_expr()
P0=J(p)-p*V-M*B0
P1=J(Y*p)-p*W-M*B1
theta=Poly(B1*V-B0*W,Y)
assert Poly(Y**2*p-k*(Y-w0)*M,Y).degree()<=5
assert theta.degree()<=3
assert expand(m1*theta.nth(0)-(w0c*Poly(P0,Y).nth(1)-c*Poly(P1,Y).nth(1)))==0
U=V*J(M)+J(p)*L
assert Poly(U,Y).degree()==8
assert expand(U-V*(J(M)+p*L)-M*B0*L-L*P0)==0
print("The original three-mark combination is self squared times the actual degree-five coefficient, modulo the first mark.")
print("Regular remaining clock tests have degrees at most two and three, with no division in the polar first mark.")
