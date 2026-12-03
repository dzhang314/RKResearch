#!/usr/bin/env python3
"""Exact original donor and scalar-profile identities for the late charge."""
import sympy as s

z,r,V,X=s.symbols("z r V X")
W0=lambda v:-v**3*(3*v**2-15*v+20)/12
Er=lambda v:(v-1)*v*(v-2)*(v-z)
Dd=lambda v:v**2*(v-1)*(3*v-7)/3
p2=lambda v:(3*z+5)/12-(z+3)*(v-1)/4-(v-2)*(v-z)/4
gamma=(V+r*r*(r-2))/(r*(r-1))
M1=(r*r-V)/2
M2=(r**3-V)/3
M3=(r**4+V*(r-2))/4
M4=(z+3)*M3-(3*z+2)*M2+2*z*M1
Wu=r**5-5*M4+V*(r*r+r-3)
for clock,amp,head in [(1,1,0),(2,-4,0),(z,z*z*(2-z),Dd(z)),(r,V,Wu)]:
    assert s.factor(head-W0(clock)-5*gamma*Er(clock)/4-amp*p2(clock))==0

K=X*(X-2)*(X-z)
E=(X-r)*Er(X)
N=(-(X-r)*K+(V/r)*Er(X))/(r-1)
for clock,amp in [(1,1),(2,-4),(z,z*z*(2-z)),(r,V)]:
    assert s.factor(N.subs(X,clock)-(clock-2)*(clock-z)*amp)==0

B=s.integrate(s.expand(Er(X)),X)
assert s.factor(W0(X)-5*B-s.Rational(5,2)*(X-z)*Er(X)+s.Rational(5,4)*K*s.diff(K,X))==0

for i in range(6):
    JP=X**(i+1)/s.Integer(i+1)
    assert s.expand(s.integrate(JP,X)+s.integrate(X**(i+1),X)-X*JP)==0
print("four literal donor amplitudes, nominal correction, and pure advance checked")
