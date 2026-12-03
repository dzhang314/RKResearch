#!/usr/bin/env python3
"""Exact scalar constants in the three-layer silent corrected-head case."""
from sympy import Matrix, Rational, expand, integrate, symbols

u,v=symbols("u v")
D=10*u*u-12*u+3
mom=Matrix([[Rational(1,2),Rational(1,3),Rational(1,4)],
            [Rational(1,3),Rational(1,4),Rational(1,5)]])
assert mom.rank()==2 and mom*Matrix([3,-12,10])==Matrix([0,0])
assert D.subs(u,1)==1
assert integrate(u**3*D,(u,0,1))==Rational(1,60)
g=integrate(u*(u-1)*D,(u,0,v))
assert expand(g-v*v*(v-1)**2*(4*v-3)/2)==0
q=Rational(3,4)
A=integrate(u*D,(u,0,q))
assert A==Rational(-27,512)
assert integrate(u*u*D,(u,0,q))==A
assert integrate(u**3*D,(u,0,q))-A==Rational(351,20480)
print("exact Jacobi silent fit, q/p=3/4, A_{q,p}/p=-27/512, and true cubic marked read")
