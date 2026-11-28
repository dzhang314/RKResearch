#!/usr/bin/env python3
"""Exact residual rank at the two endpoint reads and normalized trace."""
from sympy import Poly, QQ, Rational as Q, cancel, gcd, symbols

h=symbols("h")
m=1+h
L=h**4-Q(6,7)*m*m*h*h+Q(3,35)*m**4
sigma=(h*h-Q(3,5)*m*m)/L
c0=(10-Q(10,9)*m)*sigma/(m*m)-Q(35,12)*(6-m)/m**4
c2=(10-Q(5,3)*m)*sigma-Q(35,12)*(6-Q(5,3)*m)/m**2
C=-(10-Q(5,3)*m-(10-Q(10,9)*m)*h*h/(m*m))/L
D=c2-h*h*c0
P=8*h**7-48*h**6-444*h**5+1100*h**4-150*h**3-2052*h*h-1263*h-219
assert cancel(D-P/(36*L*m**4))==0
f=Poly(P,h,domain=QQ).monic()
assert [(q.degree(),e) for q,e in f.factor_list()[1]]==[(7,1)]
for named in (c0,C,m,L):
    assert gcd(f,Poly(cancel(named).as_numer_denom()[0],h,domain=QQ)).degree()==0
print("endpoint/trace pivot true rank loss: degree 7; c0, C, m, L remain nonzero")

z,w,J,E0= symbols("z w J E0")
E=((L/z-J*z)+(L/w-J*w))/2
assert cancel(E-(z+w)*(L/(z*w)-J)/2)==0
assert cancel(E.subs(J,L/(z*w)-2*E0/(z+w))-E0)==0
print("exceptional coefficient branch resolves affine J without hidden rank zero")
