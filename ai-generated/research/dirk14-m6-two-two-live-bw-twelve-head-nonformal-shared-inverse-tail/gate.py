#!/usr/bin/env python3
"""Exact coefficient checks of the inverse weighted third gate."""
import sys
from fractions import Fraction as F
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
if direct:
    from direct_poly import var,equiv
    a,b,z,X=map(var,range(4))
else:
    import sympy as S
    a,b,z,X=S.symbols("a b z X")
    def equiv(u,v): return S.expand(S.together(u-v).as_numer_denom()[0])==0
delta=a*(2*a-3)/(6*(a-1))
Ra=a**3/(6*(a-1))
assert equiv(delta*a,a*a/2-Ra) and equiv(delta*a*a,a**3/3-Ra)
ell=a*(a-3)/2
assert equiv(delta*a**3,a**4/4+ell*Ra)
L=ell+a+b-a*b
assert equiv(L,(a-1)*(a/2-b))
def J(t): return t**4/4-(a+b)*t**3/3+a*b*t*t/2
def Jx(t): return t**5/5-(a+b)*t**4/4+a*b*t**3/3
Rb=-J(b)/L
assert equiv(Rb,b**3*(b-2*a)/(6*(a-1)*(a-2*b)))
phi=(6*(a-b)**2*X-a*b*(a+b))/(5*(a-2*b)*(2*a-b))
phiz=(6*(a-b)**2*z-a*b*(a+b))/(5*(a-2*b)*(2*a-b))
phia=(6*(a-b)**2*a-a*b*(a+b))/(5*(a-2*b)*(2*a-b))
phib=(6*(a-b)**2*b-a*b*(a+b))/(5*(a-2*b)*(2*a-b))
assert equiv(phia*J(a),Jx(a)) and equiv(phib*J(b),Jx(b))
F=z*(a*a+b*b-4*a*b)+a*b*(a+b)
assert equiv(Jx(z)-phiz*J(z),z*z*(z-a)*(z-b)*F/(10*(a-2*b)*(2*a-b)))
# Independent direct check of the headless elimination, without dividing by R_Z.
R=a+b; P=a*b
j=12*J(z)/(z*z)
k=60*Jx(z)/(z**3)
assert equiv(3*j,9*z*z-12*R*z+18*P)
assert equiv(3*k-10*j,6*z*z-5*R*z)
assert equiv(5*j+4*(5*R*z-6*z*z),30*P-9*z*z)
print("Literal first two mates and cubic calibration; undivided reflected third bracket and exact headless alternative.")
