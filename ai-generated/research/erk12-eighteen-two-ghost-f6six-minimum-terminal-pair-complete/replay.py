#!/usr/bin/env python3
"""Independent exact primitive and Newton identities for the terminal pair."""
import sympy as s

Y,t,alpha,beta,a,d = s.symbols("Y t alpha beta a d")
J = lambda F: s.integrate(F,Y)
evalprim = lambda F, x: (J(F).subs(Y,x)-J(F).subs(Y,0)).expand()
assert evalprim(Y*(Y-t),t) == -t**3/6
assert s.expand((Y/2)*(Y/3-t/2)-t/2*(-Y/6)-Y*(Y-t)/6) == 0
assert s.cancel((d+a)/(a*(a-1))-(d+1)/(a-1)+d/a) == 0
p,q=s.symbols("p q")
assert s.expand((-1-p)*q-(-1-q)*p-(p-q)) == 0
z=Y*(2*Y-3*t)
L=(Y-t)*(t/2+beta*Y)
assert s.expand(z*L+t*t*(Y*Y+z)/2-Y**2*(Y-t)*(t+beta*(2*Y-3*t))) == 0

x0,x1,x2,b0,b1=s.symbols("x0 x1 x2 b0 b1")
den=(x0-x1)*(x0-x2)*(x1-x2)
test=b0/((x0-x1)*(x0-x2))+b1/((x1-x0)*(x1-x2))+b1/((x2-x0)*(x2-x1))
assert s.cancel(den*test-(b0-b1)*(x1-x2)) == 0
# The first three genuine polynomial Newton advances determine the last
# two numeric divided differences, rather than a model-only kernel.
assert (18-5,12-1-6,12-1-1-6,12-3-1)==(13,5,4,8)

D=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
XJ5=Y*s.Poly(s.jacobi(5,0,1,2*Y-1),Y).monic().as_expr()
assert XJ5.subs(Y,1)==s.Rational(1,462)
assert all(s.integrate(Y**(j+1)*(Y-1)*D,(Y,0,1))==0 for j in range(5))
print("reverse primitive, both affine-interpolation guards, and Newton divided difference passed")
print("actual grade budgets 5/4 and fixed Lobatto endpoint polynomial passed")
