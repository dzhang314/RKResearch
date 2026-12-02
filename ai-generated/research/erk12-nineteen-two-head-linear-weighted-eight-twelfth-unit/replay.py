"""Two exact affine interpolation factorizations for the last unit case."""

import sympy as s

y,t,r=s.symbols("y t r")
pn=lambda n:(t-y+(y-1)*r*t**(n-1))/(t-1)
L=(y-1)*(y-t)
B=(r-1)*y+r*t-1
assert s.cancel((t-1)*(y**3*pn(1)-pn(4))-L*(y*B+r*t*t-1))==0
assert s.cancel((t-1)*(y*y*pn(1)-pn(3))-L*B)==0
print("two exact interpolation factors with original adjacent read")
