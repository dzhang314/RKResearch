#!/usr/bin/env python3
from sympy import Poly, QQ, symbols
u,w=symbols('u w')
k=1+2*u-u*u; d=-2+u+4*u*u-u**3
f=(u-2)*(4*u*u+u-2); q=u**5-6*u**4+8*u**3+8*u*u-3*u-2
a=-(u-2)*(u*u+u-1); b=(u-2)*(u-1)**2
j=3*(d-2*a)*w+3*(a-b)*w*w+b*w**3+b-3*a
lhs=d*k*j-(k*f+q*w)*(d+2*a*w+b*w*w)
rhs=-2*u**3*(u-2)*(u-1)**2*w*(w-u)*(w-2*u)
assert Poly(lhs-rhs,u,w,domain=QQ).is_zero
print('exact cubic divided difference identity for the literal four-row fit')
