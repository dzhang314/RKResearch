"""The exact first-two-clock cut with a potentially transmitting repeated endpoint."""
from sympy import Rational as Q, symbols, integrate, factor, expand
Y,l,t=symbols("Y l t")
I=lambda u,s:integrate(u,(Y,0,s))
D=Y*(Y-1)*(Y-l)
F=I(D,t)*I(Y*D,l)-I(Y*D,t)*I(D,l)
assert factor(F-l**3*t**2*(t-l)**2*(5-3*l-(4-2*l)*t)/120)==0
assert expand(5-3*l-(4-2*l)*t-((1-l)+(4-2*l)*(1-t)))==0
D=Y*Y*(Y-l)
F=I(D,t)*I(Y*D,l)-I(Y*D,t)*I(D,l)
assert factor(F-l**4*t**3*(t-l)**2/60)==0
r=symbols("r")
D=Y*(Y-r)
F=I(D,r)*I(Y*D,l)-I(Y*D,r)*I(D,l)
assert factor(F+r**3*l**2*(r-l)**2/24)==0
print("Exact true first-two primitive determinants, including the optional reverse-one donor, and spike-covector independence")
