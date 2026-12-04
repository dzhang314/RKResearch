"""Exact coefficient audit of the dead-fifth moment comparison."""
import sys
from math import comb
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
x,u,Da,a,b,C,E=s.symbols("x u Da a b C E")
D=lambda u:1-b*u
X=lambda u:C+u*E
B=(1-Da*(u+1))*D(u+1)*X(u)-(u+1)*a*(1-Da*u)*X(u+1)
assert s.degree(B,u)==3 and s.expand(B.subs(u,-1)-(C-E))==0
R=(1-Da*(u+1))*D(u+1)-a*(1-Da*u)*(u+2)
if mode=="fast":
    assert s.expand(B.subs(E,C)-C*(u+1)*R)==0
    rr=s.Poly(R,u)
    assert s.expand(rr.nth(2)-Da*(a+b))==0
    assert s.expand(rr.nth(1).subs(a,-b)+Da)==0
    assert s.solve(s.Poly(R.subs(Da,0),u).all_coeffs(),(a,b))=={a:1,b:-1}
else:
    assert s.rem(s.expand(B.subs(E,C)),C*(u+1),u)==0
    vals=[s.expand(R.subs(u,i)) for i in (0,1,2)]
    assert s.expand(vals[2]-2*vals[1]+vals[0]-2*Da*(a+b))==0
    assert s.expand((vals[1]-vals[0]).subs(a,-b)+Da)==0
    assert s.solve([v.subs(Da,0) for v in vals],(a,b))=={a:1,b:-1}
L=sum((-1)**(7-j)*comb(7,j)*comb(7+j,j)*x**j for j in range(8))
assert s.expand(s.diff(x*(1-x)*s.diff(L,x),x)+56*L)==0
D0=s.diff(L,x)/56
assert s.expand(s.Poly(x*D0,x).integrate().as_expr()-(x*L+x*(1-x)*s.diff(L,x)/56)/56)==0
print("The dead fifth forces positive t dt moments and contradicts the fixed Lobatto numerator.")
