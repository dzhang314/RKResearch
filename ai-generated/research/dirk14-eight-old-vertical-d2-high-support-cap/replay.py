"""Exact three-clock Lobatto primitives and monomial first-deviation taps."""
from sympy import Rational as Q, expand, sqrt, symbols

a,b=(1-sqrt(5)/5)/2,(1+sqrt(5)/5)/2
nodes=[0,a,b,1]
weights=[Q(1,12),Q(5,12),Q(5,12),Q(1,12)]
for j in range(6):
    assert expand(sum(w*u**j for w,u in zip(weights,nodes))-Q(1,j+1))==0
assert 0<a<b<1
v,w,d,h=symbols("v w d h")
for m in [1,2,3]:
    p=d*v*h-d*v*v/(m+2)
    q=d*v*v*h-d*v**3/(m+3)
    assert expand(v*p-q+d*v**3/Q((m+2)*(m+3)))==0
print("Exact degree-five four-donor Lobatto marks and genuine monomial first-deviation incompatibility.")
