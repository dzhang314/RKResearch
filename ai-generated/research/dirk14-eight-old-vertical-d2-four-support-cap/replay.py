"""Exact four-support Vandermonde and direct saturated sign formula."""
from math import prod
from sympy import Matrix, expand, integrate, symbols

x=symbols("x0:4")
V=Matrix([[u**k for k in range(4)] for u in x])
assert expand(V.det()-prod(x[j]-x[i] for i in range(4) for j in range(i+1,4)))==0
t,y=symbols("t y")
assert integrate(t*(t-y),(t,0,y))==-y**3/6
print("Four physical support labels give the complete four-pad flag; the direct saturated proper-repeat test is nonzero.")
