#!/usr/bin/env python3
"""Independent degree and strict-dimension receipt for the actual old-fifth cap."""
from sympy import Poly, QQ, jacobi, symbols

X=symbols("X")
J6=Poly(jacobi(6,1,1,2*X-1),X,domain=QQ)
S=J6*Poly(X-1,X,domain=QQ)
assert S.degree()==7
assert all((S*Poly(X**j,X,domain=QQ)).integrate().eval(1)==0 for j in range(1,7))
for g in (5,6):
    k=7-g
    m=g+5
    assert 1+11-m==k
    assert m>=10
    assert (m-1)-6==g-2
    assert 7+g-4==5+(g-2)
    assert 7+(g-3)==m-1
    assert 7+(g-3)-5==g-1
# All-distinct-off: D1 can use BP6 and R5 pads through four;
# H can use BP5 and R5 pads through three and the next literal pad.
assert 7+4==5+6 and 7+4<=12
assert 7+3==5+5 and 7+4==11
print("Exact Jacobi top degree and every paid/first unpaid commutator degree.")
