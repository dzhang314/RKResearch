"""Exact raw release identities and scalar continuity without division by K9(a)."""
from sympy import Rational, factor, symbols
A,B,S,la,lb,lw,Ka,Kb,a,b,x= symbols("A B S lambda_a lambda_b lambda_w K_a K_b a b X")
def eq(a,b=0):
    assert factor(a-b)==0,(a,b)
mwa=A*A*(3*B-2*A)/(2*B*S)
mwb=B*B/(2*S)
mba=A*A*(A-B)/(B*B)
na=la*mwa/lw; nb=lb*mwb/lw
Q=na*Ka+nb*Kb
va=-Q/((b-a)*na);vb=Q/((b-a)*nb)
g=a-Ka/va
eq((b-g)*vb,Kb)
eq(g,(b*na*Ka+a*nb*Kb)/Q)
eq(na*va+nb*vb)
tau=-B/(3*B-2*A)
sig=tau*(g-a)
eq(tau*Ka+sig*va)
eq((la/lb*mba*va).subs(b,a+A-B),
   (tau*Kb+sig*vb).subs(b,a+A-B))
d3=la*(B**3*mba+S**3*mwa-A**4/4)*va+lb*(S**3*mwb-B**4/4)*vb
eq(d3,lb*vb*B**3*(A-B)**2/(4*(3*B-2*A)))
print("actual off-old response line, effective mark, two vector feeds and signed original third adjoint")
one=Rational(1)
eq((x-a)*(x-one)-(b-a)*(x-one),(x-b)*(x-one))
eq((x-a)*(x-b)-(1-a)*(x-b),(x-b)*(x-one))
m1,m2,m3,eps12,eps13,s=symbols("m1 m2 m3 epsilon12 epsilon13 s")
zero=Rational(0)
e12=-m2+a*zero
e13=(s+a)*e12-(m3-a*m2)
eq(e12,-m2);eq(e13,s*(-m2)-m3)
print("guarded b and terminal cardinal differences, and the two scalar errors specialize without dividing by K9(a)")
