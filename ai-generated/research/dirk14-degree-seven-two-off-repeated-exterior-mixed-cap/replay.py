#!/usr/bin/env python3
"""Mixed local/vertical raw H and its next literal quartic determinant."""
from hashlib import sha256
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent.parent
for name,sha in (
    ("dirk14-degree-seven-five-shared-usable-donor-lemma",
     "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728"),
    ("dirk14-degree-seven-two-off-repeated-exterior-final-old-cap",
     "3c5d1970681250ddbc9010ffcef1abb609658858c562595be03066743d316309"),
):
    assert sha256((here/name/"SHA256SUMS").read_bytes()).hexdigest()==sha
p,s,t,u,x=S.symbols("p s t u x")
J=lambda f,z:sum(a*z**(i[0]+1)/(i[0]+1)for i,a in S.Poly(f,x).terms())
ap=S.cancel(J(x*(x-s)*(x-t),t)/(p*(p-s)*(p-t)))
aS=S.cancel(J(x*(x-p)*(x-t),t)/(s*(s-p)*(s-t)))
assert S.cancel(ap-t**3*(2*s-t)/(12*p*(p-s)*(p-t)))==0
assert S.cancel(aS-t**3*(2*p-t)/(12*s*(s-p)*(s-t)))==0
assert J(x*(x-t),t)==-t**3/6
assert ap.subs(t,2*s)==0 and S.cancel(aS.subs(t,2*s)-4*s/3)==0
assert aS.subs(t,2*p)==0 and S.cancel(ap.subs(t,2*p)-4*p/3)==0
eta=-ap/aS
delta=-J(x*(x-p)*(x-s)*(x-t),t)/((p-s)*ap)
Pp=x*(x-s)*(x-t)*(x-u)
PS=x*(x-p)*(x-t)*(x-u)
A=Pp.subs(x,p)/(p-s)-delta
B=-PS.subs(x,s)/((p-s)*eta)-delta
det=A*J(PS,u)-B*J(Pp,u)
assert S.cancel(det-p*u**3*(p-s)*(p-t)*(t-u)**3/(10*(2*s-t)))==0
print("The two actual mixed-marker quartic reads have the stated nonzero determinant.")
