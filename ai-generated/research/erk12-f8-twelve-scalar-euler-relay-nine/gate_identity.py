"""Derive the first physical cubic gate independently as a rational function."""
from math import prod
from sympy import Rational as Q, Poly, symbols, factor, integrate
T=list(map(Q,['1/8','3/10','4/5','21/73','6/7','9/13','2/5','7/10','5/8','2/19']))
X,k=symbols("X k")
g=[integrate(X*(X-1)*prod(X-t for j,t in enumerate(T)if j!=i),(X,0,1))for i in range(3)]
s,u=T[1]/T[0],T[2]/T[0]
hs=-g[0]*(1+k*(s-1))/(2*g[1])
hu=-g[0]*(1+k*(u-1))/(2*g[2])
r=s*s/2+hs
E=Q(2,3)+(u-1)/(s-1)*((r-s**3/3)/hs-Q(2,3))
F=-(u-1)/(s-1)*r/(2*hs)
a0=u*u/2+hu
a1=u**3/3+hu*E
v=(a1-a0)/(s*(s-1));p=a0-s*v
G=factor(-p/2+hs*v-hu*F)
C=217737558700489*k**3+30591522498489460*k**2+41798908044472309*k+14320321996486350
assert factor(G+8*C/(132042457279205*(7*k+5)))==0
assert Poly(C,k).eval(-Q(5,7))!=0
print('independent first-rank primitive compatibility: exact displayed slope cubic and its live pole')
