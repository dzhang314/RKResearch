#!/usr/bin/env python3
"""Exact original early centered determinant and the independent late P4 obstruction."""
from sympy import Poly,Rational as Q,cancel,prod,symbols

x,s,t,u,r=symbols("x s t u r")
I=lambda p,y:Poly(p,x).integrate().eval(y)
nodes=(0,s,t,1,u)
card=lambda y:prod((x-v)/(y-v) for v in nodes if v!=y)
a,b=card(s),card(t)
D=I(a,u)*I(b,1)-I(a,1)*I(b,u)
assert cancel(D+u**3*(u-1)**3/(120*s*t*(s-1)*(s-t)*(s-u)*(t-1)*(t-u)))==0
print("Exact centered two-share determinant for the early physical return.")

P=x*(x-1)*(x-r)
K=lambda q:sum(Poly(q,x).nth(i)*a for i,a in enumerate((0,0,1,Q(3,2),Q(9,5))))
assert cancel(I(P,r)-r**3*(2-r)/12)==0
assert cancel(K(P)+(2*r-1)/2)==0
assert I(P,r).subs(r,Q(1,2))==Q(1,64)
h=r**3*(2-r)/(6*(2*r-1))
assert cancel(I(x*P,r)+h*K(x*P)+r**3*(r-1)**3/(10*(2*r-1)))==0
print("Exact late literal trio retap: the original cubic polar fails undivided and the quartic has only collisions.")
