"""Exact weighted reverse identities and the monic norm correction without deleted reads."""
from sympy import Poly, Rational as Q, div, expand, symbols
X,Y,a,b,c,r,k,d0,d1,d2,d3,d4=symbols("X Y alpha beta c r k d0 d1 d2 d3 d4")
def D(P):
    return sum(v*Y**(i+1)/(i+2)for (i,),v in Poly(P,Y).terms())
W=sum(v*Y**i for i,v in enumerate((d0,d1,d2,d3)))
assert expand(D(D(W))-Y*D(W)+D(Y*W))==0
Q4=(D(W)-(a+b*Y)*W)/c
assert expand(c*D(Q4)-(Y-a)*D(W)+(1+b)*D(Y*W))==0
print("exact weighted reverse operator identity through a genuine cubic remainder")
T=1-X
J5=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
B4=sum(v*X**i for i,v in enumerate((d0,d1,d2,d3,d4)))
U5=J5+B4
def I(P):
    return sum(v/(i+1)for (i,),v in Poly(P,X).terms())
H=I(X*T*J5**2)
assert H>0 and I(X*T*U5*J5)==H
assert Poly(T*X*U5*J5,X).coeff_monomial(X**12)==-1
F=X**4+d3*X**3+d2*X**2+d1*X+d0
for P in (F,X*F,J5,X*X*F-X*J5):
    assert expand(I(X*T*U5*P)-H*Poly(P,X).coeff_monomial(X**5)-I(X*T*B4*P))==0
print("original T-weighted monic norm H and all uneliminated coefficient-twelve cancellations",H)
C2=X*X+d1*X+d0;R6=F*C2+k*J5;W2=J5-(X-r)*F
U3=X**3*F-(X-d1-k)*R6
expected=(k*X**2+(d1*d1+k*d1-d0)*X+d0*(d1+k))*F-k*(X-d1-k)*J5
assert expand(U3-expected)==0
assert expand(X*X*F-X*J5-r*X*F+X*W2)==0
print("literal fourth raw remainders, M4 reduction and original XW row")
