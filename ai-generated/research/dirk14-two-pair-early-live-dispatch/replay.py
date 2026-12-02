#!/usr/bin/env python3
"""Exact literal early-read timing and live-height algebra."""
from sympy import Matrix,Poly,QQ,Rational as Q,expand,prod,solve,symbols
Y,r,u,s,t,a,b,c=symbols("Y r u s t a b c")
J=lambda f:Poly(f,Y).integrate().as_expr()
M2=Y*(Y-r)
assert expand(-6*M2.subs(Y,1)-6*(r-1))==0
M3=M2*(Y-u)
ell=3*(r-1)*(r-2)
assert expand(ell-6*M3.subs(Y,1)-3*(r-1)*(r-2*u))==0
assert expand(J(M3).subs(Y,u)-u**3*(2*r-u)/12)==0
assert J(M3).subs(Y,u).subs(u,r/2).expand()==r**4/64
M4=Y*(Y-1)*(Y*Y-s*Y+t)
sol=solve([J(M4).subs(Y,1),J(Y*M4).subs(Y,1)],[s,t])
assert sol=={s:1,t:Q(1,5)}
p=Y**3-Y*Y+Y/5
assert expand(J(J(J(p)))-Y**4*(Y-1)**2/120)==0
assert M4.subs(sol).expand()==((Y-1)*p).expand()
print("Original first two hull corrections are live; the true three-clock unequal repeat would force two earlier zero heights.")
for k in (1,2,3):
    qs=[a,b,c][:k]
    A=Matrix([[x**j for x in qs]for j in range(k)])
    assert expand(A.det()-prod(v-u for i,v in enumerate(qs)for u in qs[:i]))==0
assert expand(J(Y*Y)-Y*J(Y)+Y**3/6)==0
print("The true marked Vandermonde forces the first four distinct proper heights live, in the stated literal read frame.")
