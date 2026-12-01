"""Exact fourth-off repeat and first-new-contact polynomials."""
from sympy import Rational as Q, symbols, integrate, cancel
v,t,h=symbols("v t h",nonzero=True)
J=lambda a:integrate(a.subs(v,t),(t,0,v))
C=v*(v-1)*(v*v-v+Q(1,5))
H=h*v*(v*v-Q(6,5)*v+Q(3,10))
k=3*h/4
F=(v-1)/2
R=v/5-Q(3,10)
q=-(v-1)/(5*h)
E=J(H)
p=J(C)
assert cancel(E+H*F-k*C)==0
assert cancel(p+H*q-R*C)==0
B=2*(F*F-k*q)
K0=-J(p)
K1=(q*(F-R)+q.diff(v)*B)/Q(6,5)
assert cancel(K0+v**3*(v-1)**3/30)==0
assert cancel(K1+(v-1)*(2*v-1)/(15*h))==0
b0=-J(E)
# Eliminate the additional vertical tap using the repeat's label 1.
# This numerator is necessary even at a zero height pivot K1.
M=C*((v-1)*E+b0)*K1*K1-C*((v-1)*F+B)*K0*K1
M+=(v-1)*(-K0-H*K1)*(p*K1-q*K0)
want=-v**4*(v-1)**6*(5*v*v-5*v+1)**2/(4500*h)
assert cancel(M-want)==0
print("Exact fourth-occurrence repeat saturation: no next separated off label.")
