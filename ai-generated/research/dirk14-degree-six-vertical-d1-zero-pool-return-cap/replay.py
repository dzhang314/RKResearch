"""Exact scalar split pole and low-K identity reductions."""
from sympy import Rational as Q, cancel, expand, symbols

r,z=symbols("r z")
kappa=3/((r-1)*(r-3))
assert cancel(kappa*(1-r)*(1-z)-1-(3*z-r)/(r-3))==0
rho=Q(1,4)
L,F,U,R,JW,JV,b0,JJ,K1,B,q=symbols("L F U R JW JV b0 JJ K1 B q")
old=(1+rho)*L*K1-R*JW+U*JV+q*b0
assert expand(old.subs({K1:JJ/L,JW:-L*U,JV:-L*F,b0:-L*B})-
              ((1+rho)*JJ-L*(U*(F-R)+q*B)))==0
assert 1+rho!=0 and rho!=1
print("Exact actual two-exterior scalar pole and three-exterior low-K identity at all true calibration rows.")
