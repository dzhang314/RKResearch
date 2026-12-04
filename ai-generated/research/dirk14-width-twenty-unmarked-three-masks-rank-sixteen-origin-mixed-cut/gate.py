#!/usr/bin/env python3
from fractions import Fraction as F
from math import comb
import sys
import sympy as S
x=S.symbols('x')
a0,a1,d0,d1,g0,g1,H=S.symbols('a0 a1 d0 d1 g0 g1 H')
A=a0+a1*x
D=d0+d1*x
G=g0+g1*x
B=S.Rational(1,6)-4*a1
E=-4*d1
K=a1+B
T=G-x*D
expected=S.expand(x*A*(g1+H+3*x*d1)-(A+x*K)*T)
if sys.argv[1]=='fast':
    V0,V1,V2=S.symbols('V Vprime Vsecond')
    left=x*T*V2+(T+x*(g1+H-x*(d1+E)))*V1
    ode=x*A*V2+(x*K+2*A)*V1+(2*B-1)*V0
    rf=S.expand((A*left-T*ode).subs(V0,0))
    assert rf==S.expand(expected*V1)
else:
    v=S.symbols('v0:4')
    V=x**4+sum(v[i]*x**i for i in range(4))
    L=lambda Z,n:x*S.diff(Z,x)+n*Z
    end=S.expand(A*(L(G*V.diff(x)+H*V,1)-x*L(D*V.diff(x)+E*V,1))-T*(L(A*V.diff(x)+B*V,2)-V))
    assert S.expand(end-expected*V.diff(x))==S.expand((A*H-x*A*E-(2*B-1)*T)*V)
assert S.degree(expected,x)<=3
assert expected.subs(x,0)==-a0*g0
f=S.div(expected.subs(g0,0),x,x)
assert f[1]==0 and S.expand(f[0].subs(x,0)-a0*(H+d0))==0
f=S.expand(f[0].subs(H,-d0))
assert f==S.expand(x*(4*d1*A-K*(g1-D)))
assert S.expand((K+4*a1)-S.Rational(1,6)-a1)==0
# If D'=0, L1 U = D V', hence U=D(x V''+V') gives
# the residual at a root by substitution without dividing by A.
v1,v2=S.symbols('v1 v2')
assert S.expand((x*A*v2+(2*A+x*K)*v1).subs(v2,-v1/x))==S.expand((A+x*K)*v1)
print('mixed fourth/fifth exponent elimination, constant/slope guards and the constant-D residual checked')
v=S.symbols('v0:4')+(S.Integer(1),)
V=sum(v[i]*x**i for i in range(5))
L2=sum(v[i]*x**i/(i+2) for i in range(5))
res=S.Poly(S.expand(L2-A*V.diff(x)-B*V),x)
for i in range(4):
    assert S.expand(res.nth(i)-((4-i)*(a1+S.Rational(1,6*(i+2)))*v[i]-a0*(i+1)*v[i+1]))==0
assert res.nth(4)==0
assert [F(-1,12)+F(1,6*(i+2))!=0 for i in range(4)]==[False,True,True,True]
z=S.symbols('z',nonzero=True)
assert S.expand((x*x-z*z)*(x*x+z*z)-(x**4-z**4))==0
if sys.argv[1]=='fast':
    t=S.symbols('t')
    poly=S.Poly(S.expand(5*S.integrate((x*t-6*a0)**4,(t,0,1))),x)
    assert poly.nth(4)==1 and poly.nth(0)==5*(6*a0)**4
    for i in range(4):
        assert S.expand((4-i)*(-S.Rational(1,6)+S.Rational(1,6*(i+2)))*poly.nth(i)-a0*(i+1)*poly.nth(i+1))==0
else:
    for c in map(F,[-4,-1,1,3,5]):
        p=[F(0)]*4+[F(1)]
        for i in reversed(range(4)):
            p[i]=(-6*c)*F(i+2,4-i)*p[i+1]
        assert p==[F(5*comb(4,i),i+1)*(-6*c)**(4-i) for i in range(5)]
        assert p[0]==5*(6*c)**4>0
        for r in map(F,[-7,-2,0,1,3]):
            assert sum(p[i]*r**i for i in range(5))>0
print('both quartic recurrences, zero constant-slope guard and positive integral polynomial checked')
