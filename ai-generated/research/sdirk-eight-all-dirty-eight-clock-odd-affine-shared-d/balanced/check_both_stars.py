#!/usr/bin/env python3
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
H,d=field('d',QQ);O=H.one
L0=3*O/35
L=lambda x:x**4-6*x*x/7+L0
J=-4*L0
sigma=(d*d-3*O/5)/L(d)
R=6*O/7+1/sigma-d*d
D=H.ring.from_expr(1183*d.as_expr()**2-729)
assert D.degree()==2 and len(D.factor_list()[1])==1
assert (R+29*O/8).numer.rem(D)==0 and (R+29*O/8).denom.gcd(D).degree()==0
U=29*d/(8*(d-2));V=29*U/(16*U-29)
Lam=(29-16*V)/29;lam=Lam*(1+U)/(1+V)
A0=-J*(1+lam)/2
A2=(lam*(44*O/7-4*U)/(1+U)+(44*O/7-4*V)/(1+V))/2
M0=2*sigma*((d-2)*V+d*R)/(1+V)
M1=-2*sigma*(4-V-2*d-R)/(1+V)
test=25*(M1+sigma*A2)/3+80*(-d*M0+sigma*A0)/9-35*(5*A0+13*A2/3)/12
for q in (U,V,Lam,lam,A0,A2,M0,M1,test):assert q.denom.gcd(D).degree()==0
assert test.numer.gcd(D).degree()==0
print('both-star d^2 field',D,'exact trace reduced numerator',test.numer.rem(D),'denominator',test.denom.rem(D))
