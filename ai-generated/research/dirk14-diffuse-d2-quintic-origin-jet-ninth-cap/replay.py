#!/usr/bin/env python3
import sympy as s
y,c,a,b,ell,P4,P5=s.symbols("y c a b ell P4 P5",nonzero=True)
Q=a+b*y
d=c*Q-y**4/ell
for j,P in [(4,P4),(5,P5)]:
    scalar=y**(j+1)/(ell*(j+1))+c*P/ell
    target=c*(y**(j-3)*Q/(j+1)+P/ell)
    assert s.cancel(target-scalar-y**(j-3)*d/(j+1))==0
print("The two true undivided outputs force a single cofactor law at every separated next receiver.")
x=s.symbols("x")
H=sum(k*x**i for i,k in enumerate(s.symbols("h0:5")))
assert s.Poly(x**3*H,x).degree()==7 and s.Poly((a+b*x)*H,x).degree()==5
G=s.Matrix([[s.Rational(1,(i+j+5)*(i+j+6))for j in range(5)]for i in range(5)])
assert all(G[:i,:i].det()>0 for i in range(1,6))
print("All eight-contact scalar degrees and the five strict negative-square principal-minor tests passed.")
