"""Exact all-real early-return fourth polar and fifth vertical-mark collision."""
from pathlib import Path
from runpy import run_path
from sympy import (Poly, QQ, Rational, cancel, expand, factor, fraction, invert,
                   rem, div)

base=Path(__file__).resolve().parent.parent
prev=run_path(str(base/"dirk14-degree-six-vertical-d1-repeat-four-rows"/"symbolic.py"))
r,t,z,h,C,J,L,T,R,p,q,mark=(prev[k] for k in ("r","t","z","h","C","J","L","T","R","p","q","mark"))
M=Poly(cancel(C.subs(t,z)*mark),h)
D=r*r-6*r+1
square=z*z*C.subs(t,z)**2*(D*z+2*r*(r+1))**2/(16*(r-3)**2*(3*r-1)**2)
assert cancel(q*q*M.nth(0)-p*q*M.nth(1)+p*p*M.nth(2)-square)==0
assert cancel(q.subs(z,0)+r*(r+1)/(2*(r-3)*(3*r-1)))==0
assert cancel(mark.subs({r:-1,z:0})+h*h)==0

w=-2*r*(r+1)/D
hw=4*r*r*(r-3)*(r+1)*(3*r-1)*(r*r-4*r+1)/(3*D**3)
qpol=5*r*r-22*r+5
assert cancel(q.subs(z,w)-r*(r+1)*qpol/(2*(r-3)*(3*r-1)*D))==0
assert cancel(p.subs(z,w)+q.subs(z,w)*hw)==0
Mp=Poly(cancel(M.as_expr().subs(z,w)-(h-hw)**2),h)
for coeff in Mp.all_coeffs():
    a,b=fraction(cancel(coeff))
    assert Poly(b,r,domain=QQ).gcd(Poly(qpol,r,domain=QQ)).degree()==0
    assert rem(rem(a,qpol,r)*invert(b,qpol,r),qpol,r)==0
print("Original fourth equations with zero/polar cases: the cleared square forces the clock, and the original polar mark is exactly a height square.")

V=Poly(cancel(L+(hw-L.subs(t,w))*C/C.subs(t,w)),t)
F=V.nth(2)-R
k=cancel(V.nth(2)*(Rational(1,3)+Poly(F,t).nth(1)))
W=expand((t-w)*C)
U=T-1-r-w
Ru,rest=div(cancel(J(W,t)+V.as_expr()*U),W,t)
assert cancel(rest)==0
assert cancel(J(V.as_expr(),t)+V.as_expr()*F-k*W)==0
assert cancel(k-4*r*(r-1)**2*(r+1)/(9*(r-3)*(3*r-1)*D))==0
assert cancel(F*Ru-k*U+t*(D*t+2*r*(r+1))/(4*(r-3)*(3*r-1)))==0
print("The true fifth polynomial is exactly a nonzero constant times t*(t-w), including the actual polar fourth height.")
