#!/usr/bin/env python3
"""Independent scalar facts used in the 3-retained-donor obstruction."""
import sympy as S
x,h=S.symbols('x h');L=1-14*x+56*x**2-84*x**3+42*x**4
moment=lambda p:sum(c/S.Integer(i+1)for (i,),c in S.Poly(p,x).terms())
G=S.Matrix([[moment(x**(1+i+j)*(1-x))for j in range(4)]for i in range(4)])
assert [moment(x**(1+i)*(1-x)*L)for i in range(4)]==[0]*4
print('Gram determinant on cubic polynomials with weight x(1-x)',G.det())
assert G.det()
P=x*(x-1)*(x-h);num=S.integrate(P,x);rr=num.subs(x,1)
print('cubic ratio minus required linear primitive, numerator',S.factor((2*h-1)*(num/rr-x*x*(3-2*x))))
assert S.factor((2*h-1)*(num/rr-x*x*(3-2*x))-3*x*x*(x-1)**2)==0
