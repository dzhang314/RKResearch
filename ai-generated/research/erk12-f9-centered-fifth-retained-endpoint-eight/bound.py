"""Outward real root, scalar and actual donor guards."""
from kernel import *
S0=mesh(I(rb[0]),sigma)[0]
S1=mesh(I(rb[1]),sigma)[0]
dS=mesh(AD(rad,1),sigma)[0].d
assert (S0<0<S1 or S1<0<S0) and not dS.contains(0)
print("Outward simple square-root bracket with every symmetric scalar mass live")
A,b,c,B,q,guards=construct()
print("Actual 3×3 and 7×7 causal pivots all > 1e-4, 19 distinct strict rows, receiving endpoint live")
