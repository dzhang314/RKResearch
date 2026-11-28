#!/usr/bin/env python3
import sympy as s
from functools import reduce
X,a,V,u,v=s.symbols('X a V u v')
d=(3-5*a)/(5-10*a)
t=(5*a*a-a-1)/(6*a-3)
m=2*t-1
def J(F,z):
    p=s.Poly(F,X)
    return sum(c*z**(k+1)/(k+1) for (k,),c in p.terms())
def tap(k,l):
    return s.factor(J(X*(X-l)*(X-1)*(X-V),V)/(k*(k-l)*(k-1)*(k-V)))
C=tap(a,d);D=tap(d,a)
U=[s.factor(C.subs(V,x)) for x in (1,t,m)]
W=[s.factor(D.subs(V,x)) for x in (1,t,m)]
print('causal taps at g,tg,sg',U,W)
ell=[s.factor(U[i-2]*W[i-1]-U[i-1]*W[i-2]) for i in range(3)]
den=s.lcm([s.denom(x) for x in ell]);h=[s.factor(x*den) for x in ell]
g=s.gcd(h);F=[s.factor(x/g) for x in h]
print('rank-three normal',F)
print('weighted monomial profiles at (1/(2t),1/2, (2t−1)/(2t))')
for k in range(7):
 print(k,s.factor(sum(x*y**k for x,y in zip(F,(1/(2*t),s.Rational(1,2),m/(2*t)),strict=True))))
