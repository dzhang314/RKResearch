#!/usr/bin/env python3
"""Exact four necessary coefficient variations and real-rank factor."""
from sympy import Poly, Rational as Q, cancel, factor, symbols

Y,A,B,C,D,E,w,T=symbols("Y A B C D E w scalarC3")
d2,d3,d4,d5=symbols("d2 d3 d4 d5")
phi=Y**5-A*Y**4+B*Y**3-C*Y**2+D*Y-E
J=lambda p:Poly(p,Y).integrate().as_expr()
rem=lambda p:Poly(p,Y).rem(Poly(phi,Y))
Dlt=d2*Y**2+d3*Y**3+d4*Y**4+d5*Y**5
R=rem(cancel((J(Dlt)-Y*Dlt/2)/Y))
eq0=-3*d4/10-A*d5/3
eq1=-d3/4+B*d5/3
eq2=-d2/6-C*d5/3+T*d5
assert cancel(R.nth(4)-eq0)==0
assert cancel(R.nth(3)-eq1)==0
assert cancel(R.nth(2)+T*d5-eq2)==0
sol={d2:(6*T-2*C)*d5,d3:4*B*d5/3,d4:-10*A*d5/9}
assert all(cancel(v.subs(sol))==0 for v in [eq0,eq1,eq2])
F=Y*phi
shift=rem(cancel((J((Y-w)*Dlt)-d5*J(F)-(Y**2/3-w*Y/2)*Dlt)/Y))
assert cancel(shift.nth(4).subs(sol)-(5*A*A-12*B)*d5/270)==0
ys=symbols("y1:6")
S=sum(ys)
B0=sum(ys[i]*ys[j] for i in range(5) for j in range(i+1,5))
assert cancel((5*A*A-12*B).subs({A:S,B:B0})-sum(y*y for y in ys)-
       sum((ys[i]-ys[j])**2 for i in range(5) for j in range(i+1,5)))==0
print("Three true direct shadow variations and the independent shifted quartic variation verified.")
print("The exact shape rank factor is a positive polynomial square sum for any separated real proper sites.")
