#!/usr/bin/env python3
import sys
import sympy as S
from fractions import Fraction as Q
y,r=S.symbols('y r')
fast=sys.argv[1]=='fast'
allW={}
for t in (0,1,2):
    w=[S.S(1)]
    for j in range(1,6):
        w.append(w[-1]*S.Rational((j+1)*(j-6)*(j+t+3),j*j*(j+t)))
    W=sum(c*y**i for i,c in enumerate(w))
    L=lambda x:S.integrate(x,(y,0,y))/y
    ell=(1-t)+6*(t+3)*y
    assert S.expand(ell*L(W)-y*(y-1)*W.diff(y)-((t-2)*y+1-t)*W)==0
    assert W.subs(y,1)==0
    V=S.div(W,y-1,y)[0]
    if t==2:
        assert S.expand(ell*L(V)-y*W.diff(y)-W)==S.expand(-y*(18*y**3-45*y**2+40*y-15)/30)
    else:
        allW[t]=W/w[-1]
print('actual scalar t split, exact normalized quintics and nonzero t=2 residual checked')
polys=[
 (r-1)*(429*r**6-1287*r**5+1485*r**4-825*r**3+225*r**2-27*r+1),
 (r-1)*(2288*r**6-6721*r**5+7535*r**4-4015*r**3+1025*r**2-109*r+3)]
intervals=[[(64,65),(204,205),(395,396),(604,605),(795,796),(935,936)],
           [(40,41),(188,189),(383,384),(597,598),(792,793),(934,935)]]
P7=1-56*r*y+756*(r*y)**2-4200*(r*y)**3+11550*(r*y)**4-16632*(r*y)**5+12012*(r*y)**6-3432*(r*y)**7
assert S.expand(P7-S.legendre(7,1-2*r*y))==0
for t,W in allW.items():
    ell=(1-t)+6*(t+3)*y
    den=y*W.diff(y)
    assert S.gcd(den,W)==1
    if fast:
        I=S.Poly(S.rem(ell*S.invert(den,W,y)*P7,W,y),y)
    else:
        cols=[S.Poly(S.rem(den*y**i,W,y),y) for i in range(5)]
        op=S.Matrix([[P.nth(j) for P in cols] for j in range(5)])
        rhs=S.Poly(S.rem(ell*P7,W,y),y)
        c=op.inv()*S.Matrix([rhs.nth(j) for j in range(5)])
        I=S.Poly(sum(c[j]*y**j for j in range(5)),y)
    P=S.Poly(polys[t],r)
    got=S.Poly(I.nth(4),r)
    assert P.monic()==got.monic()
    for a,b in intervals[t]:
        assert P.eval(S.Rational(a,1000))*P.eval(S.Rational(b,1000))<0
    assert P.eval(1)==0
    G=S.resultant(W,P7 if fast else I.as_expr(),y)
    assert S.degree(S.gcd(G,P.as_expr()),r)==0
    const=I.nth(0)
    assert S.Poly(S.gcd(const,P.as_expr()),r).monic().as_expr()==(1 if t==0 else r-1)
    if t==0:
        assert S.degree(S.gcd(const-1/W.subs(y,0),P.as_expr()),r)==0
print('two exact Legendre interpolation pencils, thirteen positive candidates and all pole/origin gcd guards checked')
