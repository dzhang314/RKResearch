"""Exact reflected trace sign and leading primitive cancellation."""
from sympy import Poly, Rational as Q, diff, prod, symbols
x,c,t,a,b,g=symbols("x c t alpha beta gamma")
old=[Q(0),Q(1,8),Q(2,7),Q(3,5),Q(4,5),Q(6,5)]
B=prod(x-(1-z) for z in old)
C=prod(c-z for z in old)
assert Poly(B.subs(x,1-c)-C,c).is_zero
def J(p,z):
    return sum(v*z**(k[0]+1)/(k[0]+1) for k,v in Poly(p,z).terms())
JX=J(B*(g-a*x),x)
M=JX.subs(x,1-c)-JX.subs(x,1)
assert Poly(M-J(C*(a-g-a*c),c),c).is_zero
assert Poly(M,c).nth(8)==-a/8
print("Exact reflection for six old sites: the true trace slope is −alpha in physical c.")

coef=symbols("p0:6")
p=sum(v*c**i for i,v in enumerate(coef))-b*t*c**6+a*t*c**7
F=J(p,c)+t*M
assert Poly(F,c).degree()<=7
assert all(Poly(diff(F,c).subs(c,z)-p.subs(c,z),*coef,a,b,g,t).is_zero for z in old)
print("Exact leading cancellation: literal corrected primitive has degree at most seven and derivative remains the actual evaluation on all six sites.")
