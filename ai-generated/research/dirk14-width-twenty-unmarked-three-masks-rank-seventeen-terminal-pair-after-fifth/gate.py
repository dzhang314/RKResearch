#!/usr/bin/env python3
import sys
from fractions import Fraction as Q
import sympy as S
y,r=S.symbols('y r')
fast=sys.argv[1]=='fast'
P7=S.legendre(7,1-2*r*y)
for t in (0,1):
    W=(y-1)*((336*y**4-539*y**3+261*y*y-39*y+1)/336 if t==0 else (126*y**4-224*y**3+126*y*y-24*y+1)/126)
    ell=1-t+6*(t+3)*y
    xWp=y*W.diff(y)
    assert S.gcd(ell,W)==1 and S.gcd(xWp,W)==1
    if fast:
        R=S.Poly(S.rem(xWp*S.invert(ell,W,y),W,y),y)
        I=S.Poly(S.rem(ell*S.invert(xWp,W,y)*P7,W,y),y)
    else:
        def interp_in_module(nu,de):
            col=[S.Poly(S.rem(de*y**j,W,y),y) for j in range(5)]
            A=S.Matrix([[p.nth(i) for p in col] for i in range(5)])
            v=S.Poly(S.rem(nu,W,y),y)
            z=A.inv()*S.Matrix([v.nth(i) for i in range(5)])
            return S.Poly(sum(z[i]*y**i for i in range(5)),y)
        R=interp_in_module(xWp,ell)
        I=interp_in_module(ell*P7,xWp)
    R0=[S.Rational(5,1596),S.Rational(25,3024)][t]
    assert R.nth(0)==R0
    assert S.degree(S.gcd(I.nth(4),R0*I.nth(0)-1),r)==0
print('both genuine terminal interpolant constants and exact sixth-diagonal gcds checked')
x,c,rho=S.symbols('x c rho')
W=x**5+sum(v*x**i for i,v in enumerate(S.symbols('w0:5')))
R1=sum(v*x**i for i,v in enumerate(S.symbols('d0:5')))+rho*x**5
RX=S.expand(x*R1-rho*x*W)
assert S.degree(RX,x)<=5 and S.expand(x*R1-RX-rho*x*W)==0
P=x*W.diff(x)+c*W
if fast:
    assert S.expand((x*W).diff(x)+(c-1)*W-P)==0
    assert S.expand((x*x*W).diff(x)+(c-2)*x*W-x*P)==0
else:
    w=S.Poly(W,x)
    p=S.Poly(P,x)
    for i in range(6):
        assert S.expand(p.nth(i)/(i+1)-(c-1)*w.nth(i)/(i+1)-w.nth(i))==0
        assert S.expand(p.nth(i)/(i+2)-(c-2)*w.nth(i)/(i+2)-w.nth(i))==0
print('two affine marked refunds and both exact sixth primitive differences checked')
