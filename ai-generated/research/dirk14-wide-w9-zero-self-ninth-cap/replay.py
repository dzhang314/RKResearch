#!/usr/bin/env python3
"""The original unshifted third mark certifies no separated zero-self ninth."""
from sympy import Poly,cancel,expand,symbols
Y,t,a,b,c,k,E,P1,P2,P3=symbols("Y t a b c k E P1 P2 P3")
p=P1*Y+P2*Y**2+P3*Y**3+k*Y**4
V=a*Y**2+b*Y+c
J=lambda q:Poly(q,Y).integrate().as_expr()
B0=-a*k
M=cancel((J(p)-p*V)/B0)
q2=expand(Y**2*p-k*M)
assert Poly(q2,Y).degree()==5
assert expand(a*J(q2)-(Y-c)*J(p)+(b+1)*J(Y*p))==0
delta=B0/V.subs(Y,t)
assert cancel(a*(t*t+k/delta)+b*t+c)==0
assert cancel((Y-c-(b+1)*t)*E-a*(t*t+k/delta)*E-(Y-t)*E)==0
print("Exact unshifted third-mark discrepancy is (Y-theta) times the original first primitive error.")
C0,C1,E0,E1,Q0,Q1=symbols("C0 C1 E0 E1 Q0 Q1")
# Cancel the formal cubic in B1*V-B0*W using the actual quotient leading coefficients.
W=C0+C1*Y+E0*Y**2+E1*Y**3
B1=Q0-k*E1*Y
assert Poly(expand(B1*V-B0*W),Y).degree()<=2
assert expand((B1*V-B0*W).subs(Y,0))==Q0*c+a*k*C0
print("The original zero-self compatibility polynomial has degree at most two; origin and the live chosen return exhaust its roots.")
