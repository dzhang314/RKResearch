#!/usr/bin/env python3
import sympy as S
x,z,y=S.symbols("x z y")
D=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
assert S.integrate(x*D,(x,0,1))==S.Rational(1,42)
assert (-((1-x)*D)).subs(x,0)==1
p=[S.Integer(0),S.Integer(1),z,y]
M=S.Matrix(4,4,lambda i,j:p[i]**j)
assert S.factor(M.det()-z*y*(z-1)*(y-1)*(y-z))==0
print("exact endpoint alias normalization and four-point cubic determinant")
