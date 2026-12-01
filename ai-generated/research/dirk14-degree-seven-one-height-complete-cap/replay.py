"""Exact openings and grade-six-only Simpson stratum in the one-height bank."""
from math import prod
from sympy import Poly, Rational as Q, cancel, symbols

r,z,t,c,g,h=symbols("r z t c g h")
H=Q(1,6)
B=3*(r-1)*(r-2)
J=lambda p,u:Poly(p,t).integrate().as_expr().subs(t,u)
def cards(x):
    return [prod((t-b)/(a-b)for b in x if a!=b)for a in x]
la=cards([0,1,r,z])[1]
raw=g-H*(J(la,z)+B*g*Poly(la,t).nth(3))
gp=-z**3*(z-2*r)/(36*(2*z-r)*(r-1))
pivot=(2*z-r)/(2*(z-1))
assert cancel(raw-pivot*(g-gp))==0
assert cancel(raw.subs(z,r/2)+r**4/(384*(r-1)*(r/2-1)))==0
print("True fourth scalar/height gate: no polar division at 2z=r, and the only zero mark is z=2r.")

z=2*r
rx=[0,1,r,z]
C=prod(t-v for v in (0,r,z,c))
w=cards([0,r,z,c])[1]
assert cancel(-J(C,c)-r**4*J(w,c)/5-c**3*(c-z)**3/(20*(c-r)))==0
assert cancel((4*r/3)*r**4+(r/3)*z**4-z**5/5-4*r**5/15)==0
f=[Poly(p,t)for p in cards(rx)]
weight=lambda u,h,g:[J(p.as_expr(),u)+p.nth(2)*h+p.nth(3)*(3*h/2+B*g) for p in f]
Q0,Q1,Qr,Qz=weight(r,0,g)
assert cancel(g-H*Q1+r*(-36*g*r+36*g+r**3)/(24*(r-1)*(2*r-1)))==0
W0,W1,Wr,Wz=weight(1,h,0)
out=W1+r**4*Wr+z**4*Wz-Q(1,5)-Q(9,5)*h-r**4*Wr/5
assert cancel(out+(6*h-1)*(2*r-1)**3/(20*(r-1)))==0
print("Actual zero-mark fourth is the Simpson high-only axis; exact separated and repeated fifth constraints and aliases are covered.")
