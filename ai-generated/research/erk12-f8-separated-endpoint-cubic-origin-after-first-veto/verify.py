"""Exact original cubic/low-fourth cross; no numerical data."""
from sympy import factor, interpolate, symbols
s,t,w=symbols('s t w')
r=s*s/(t*(3*s-2*t))
a,b=2*t/s,(s-2*t)/s**2
assert factor(a+b*s-1)==factor(a+b*t-1/r)==0
G=lambda y:(s+t)*y**3/3-s*t*y*y/2-y**4/4
H=lambda y:a*y*y/2+b*y**3/3
def P(f):return interpolate([(0,0),(s,f(s)),(t,r*f(t))],w)
g=factor(G(w)*P(H)-H(w)*P(G))
assert factor(g-s*w**3*(s-w)*(t-w)**2/(4*(3*s-2*t)))==0
print("Original actual YR read and affine cubic ratio verified")
print("Original third-scalar fourth cross before any extra division:",g)
