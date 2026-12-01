"""Arithmetic anchors for the genuine degree-seven reverse flag."""
from math import prod
from sympy import Matrix, Poly, Rational as Q, expand, symbols

c,s,x,t=symbols("c s x t")
J=lambda p:Poly(p,c).integrate().as_expr()
I=lambda p:J(p).subs(c,1)
for k in range(8):
    for j in range(6):
        a=(1-c)**j*c**(k+1)/(k+1)
        b=(1-c)**(j+1)*c**k/(j+1)
        assert Poly(a,c).degree()<=13 and Poly(b,c).degree()<=13
        assert I(a)==I(b)
print("All 48 reflected scalar monomial cancellations fit the true degree-thirteen budget for the six adjoint flags.")

old=[Q(1),Q(1,3),Q(2,5),Q(-1,7),Q(11,12)]
B=prod(c-a for a in old)
assert [
    [Poly(B*c**j,c).eval(a)for a in old]for j in range(6)
]==[[0]*5]*6
for k in (2,3,4,5):
    assert Poly(B*c**k,c).degree()==5+k
assert Poly(B*c**3,c).degree()==8 and B.subs(c,1)==0
new=[Q(i,23)for i in range(1,10)]
assert all(B.subs(c,q)!=0 for q in new)
assert Matrix([[B.subs(c,q)*q**j for q in new[:6]]for j in range(6)]).det()!=0
print("Actual c^8 completes the decoder commutator degree, and B5 P5 has a six-coordinate cardinal test off all old sites.")

for m in (1,2,3):
    p=c**m*B*B
    assert Poly(p,c).degree()==10+m
    assert I(p)>0
assert expand((s*x*x-x**3/3)-x*(s*x-x*x/2)-x**3/6)==0
print("The weighted polynomial-square obstruction fits degree 13 for all three monomial exponents; true triangular C3 fails at the first nonzero clock.")
