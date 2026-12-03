"""Exact operator reduction at both physical contacts."""
from sympy import Rational as Q, Poly, expand, symbols
X,T,a,c,h,r,y=symbols("X T alpha c h r y")
Lx=X+a-1
# Difference of the affine values, with the already earned h contact.
assert expand(((h-r)*Lx-c).subs(c,(h-r)*(h+a-1))-(h-r)*(X-h))==0
# The undivided late contact polynomial has exact degree two and ordinary monic leading coefficient.
p=(X-r)*Lx-c
assert Poly(p,X).degree()==2 and Poly(p,X).LC()==1
assert expand(p.subs(X,1-T)-(T*T-(2-r+a-1)*T-(c-(1-r)*a)))==0
# True weighted Fubini annihilation: J(X P)/X has degree <=4 when deg P<=3.
J5=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
def I(P):return sum(v/(i+1)for (i,),v in Poly(P,X).terms())
for i in range(4):
    assert I(X*(1-X)*J5*X**(i+1)/(i+2))==0
print("original degree-three Fubini rows of D(J5) vanish; both true contacts are roots of one monic quadratic")
