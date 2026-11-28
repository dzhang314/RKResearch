#!/usr/bin/env python3
"""Exclude an identically zero paid fourth-singleton polynomial."""
from sympy import QQ, Poly, Rational as Q, cancel, gcd, symbols

u=symbols("u")
d=-2+u+4*u*u-u**3
a=-(u-2)*(u*u+u-1)/d
b=(u-2)*(u-1)**2/(2*d)
h=u*(2*u-1)/(u-1)**2
m=1+h
assert cancel(b*(h-1)+a/2)==0
L=cancel(h**4-Q(6,7)*m*m*h*h+Q(3,35)*m**4)
sigma=cancel((h*h-Q(3,5)*m*m)/L)
R=cancel(Q(6,7)*m*m+1/sigma-h*h)
V0=cancel((Q(1,2)-a)*h+(a/2-b)*h*h+b*h**3/3-a/2+b/3)
V1=cancel(b*h*h+(a-2*b)*h+Q(1,2)-a+b*R/3)
def pn(f):return Poly(f.as_numer_denom()[0],u,domain=QQ).monic()
q,r=pn(V0),pn(V1)
assert q.degree()==7 and r.degree()==9
assert gcd(q,r).degree()==0
for f in (V0,V1):
    # Denominators come from exactly u-1,D0 and the genuine L/sigma guards.
    support=Poly(u-1,u)*Poly(d,u)*pn(L)*pn(sigma)
    denom=Poly(f.as_numer_denom()[1],u,domain=QQ)
    while denom.degree()>0:
        D=denom.gcd(support)
        assert D.degree()>0
        denom=denom.exquo(D)
print("nonzero fourth primitive polynomial: exact degree-7/9 matching restrictions are coprime")
