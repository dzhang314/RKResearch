from sympy import symbols, Poly, expand, integrate, Rational as Q
from math import prod
c,X = symbols("c X")
p=symbols("p0:9")
P=sum(u*c**j for j,u in enumerate(p))
J=Poly(P,c).integrate().as_expr()
for j in range(6):
    F=expand((1-c)**j*J-(1-c)**(j+1)*P/(j+1))
    assert Poly(F,c).degree()==9+j
    assert integrate(F,(c,0,1))==0
    for s in (6,7,8):
        if j<=4 or s<=7:
            assert s+2+j<=14
            assert s+j+1<=13
assert Poly(F,c).nth(14)==-Q(5,18)*p[8]
assert expand(c**14-(1-c)**14).as_poly(c).degree()==13
print("All actual scalar/mark grades and the -5/18 degree-fourteen scalar-error coefficient.")

A=symbols("a0:9")
Dao=sum(u*c**j for j,u in enumerate(A))
K8=Dao-c**9/9
assert Poly(J+p[8]*K8,c).degree()<=8
C=symbols("C0:9")
DC=sum(u*c**j for j,u in enumerate(C))
B=prod(c-j for j in range(6))
assert Poly(expand(DC-c*P+p[8]*B*c**3),c).degree()<=8
print("Exact unary top cancellation and reflected clock sign at the single degree-nine quotient.")
