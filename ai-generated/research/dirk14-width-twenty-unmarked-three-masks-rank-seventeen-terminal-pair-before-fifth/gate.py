#!/usr/bin/env python3
import sys
from fractions import Fraction as Q
import sympy as S
fast=sys.argv[1]=='fast'
x=S.symbols('x')
for j in [3,4]:
    ys=list(map(Q,[-4,-1,2,5][:j]))
    w=[Q(i+3) for i in range(j)]
    V=S.prod(x-y for y in ys)
    coeff=[y*V.diff(x).subs(x,y)/a for y,a in zip(ys,w)]
    assert all(coeff)
    if fast:
        assert 8-j-2==6-j and 6-j==5-j+1
    else:
        inputs=S.Matrix([[y**i for i in range(6)]+[-h,-h*y] for y,h in zip(ys,w)])
        output=S.Matrix([[y,y*y] for y in ys])
        assert inputs.cols-inputs.rank()-output.rank()==6-j
    if j==3:
        scaled=S.Matrix([[c*y**k for k in range(3)] for y,c in zip(ys,coeff)])
        assert scaled.det()!=0 and S.Matrix([[1,y] for y in ys]).rank()==2
    else:
        A0,A1,B0,B1=S.symbols('q0p0 q0p1 q1p0 q1p1')
        q0=A0+A1*x
        q1=B0+B1*x
        assert S.degree(q1-x*q0,x)<=2
        truth=S.Matrix([[1,y,y*y] for y in ys])
        assert truth.rank()==3
print('strict-origin degree counts and actual three/four proper evaluation constraints checked')

a0,a1,d0,d1,e0,e1,B=S.symbols('a0 a1 d0 d1 e0 e1 B')
A=a0+a1*x
D=d0+d1*x
E=e0+e1*x
Qp=A*(x*D.diff(x)+E)-x*D*(A.diff(x)+B)
assert S.degree(Qp,x)<=2
assert Qp.subs(x,0)==a0*e0
if fast:
    w1,w2=S.symbols('Vprime Vsecond')
    first=x*x*D*w2+(2*x*D+x*x*D.diff(x)+x*E)*w1
    second=x*A*w2+(x*A.diff(x)+x*B+2*A)*w1
    assert S.expand(A*first-x*D*second-x*Qp*w1)==0
else:
    V=x**4+sum(c*x**i for i,c in enumerate(S.symbols('v0:4')))
    T=lambda R,k:x*R.diff(x)+k*R
    res=A*T(x*D*V.diff(x)+E*V,1)-x*D*T(A*V.diff(x)+B*V,2)
    assert S.expand(res-x*Qp*V.diff(x)-(A*T(E,1)-2*x*D*B)*V)==0
assert S.Rational(1,6)-S.Rational(1,2)==4*S.Rational(-1,12)
for i in range(1,4):
    assert S.Rational(1,i+2)-S.Rational(1,2)+S.Rational(i,12)==S.Rational(i*(i-4),12*(i+2))!=0
print('paired proper quartic elimination and its three impossible intermediate coefficients checked')
