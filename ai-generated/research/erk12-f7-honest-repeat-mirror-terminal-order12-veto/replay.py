#!/usr/bin/env python3
"""Exact local identities for the mirror-terminal honest-repeat dispatch."""
import sympy as S
F=S.Rational
v,z,t,h,u,Lz,Lp=S.symbols("v z t h u Lz Lp")
theta_z=2*z-z*z
eta=1/(2-z)
g=z*(t-h)+(1-z)*(t*t/2-h/2)-eta*(t-1)*h
theta=S.factor(S.solve(g,h)[0])
assert S.factor(theta.subs(t,z)-theta_z)==0
assert S.factor(theta.subs(t,1)-1)==0
D=z*z-z-2*t
assert D.subs(t,z)==z*z-3*z
assert D.subs(t,1)==z*z-z-2
assert S.factor(D.subs(t,z))==z*(z-3)
assert S.factor(D.subs(t,1))==(z-2)*(z+1)
# At a repeated interior clock the physical D3/nu ratio agrees despite any
# unknown honest split. Pay it directly on the two possible lost pivots.
q0=t-h;q1=t*t/2-h/2
D3=(z*z+z+1)*q1-z*(z+1)*q0-t**4/4
D3a=S.expand(D3.subs({z:3,t:3}))
D3b=S.expand(D3.subs({z:-1,t:1}))
assert D3a==F(9,4)+F(11,2)*h
assert D3b==F(1,4)-h/2
assert S.solve(D3a-F(19,4)*h,h)==[-3]
assert S.solve(D3b+F(1,4)*h,h)==[1]
# Adjacent last honest repeats: the earlier one's pure rows fix h=1.
assert S.solve((1-h)-(F(1,2)-h/2),h)==[1]
# Zero grouped nu: penultimate is a singleton at z=2u. This gives the
# exact coefficient of the remaining D2 row along the honest difference.
vz=Lz*z/Lp
D2z=Lz*z*u*u-Lz*z**3/3
assert S.factor((D2z/vz).subs(z,2*u))==-Lp*u*u/3
assert S.factor((-Lp*u*u/3-Lp*u*u+Lp*z*z/3).subs(z,2*u))==0
# Usual two-receiver last-three incompatibility after harmless aggregation.
beta=-(z-1)/(3*(2-z))
rem=S.factor(((z+1)*q1-z*q0-t**3/3-(-F(1,3)+beta*(t-1))*h).subs(h,theta))
assert S.factor(rem-2*t*(z-t)**2*(t-1)/(3*D))==0
# Grade costs for the d0/d1/d2 tests on the true extension and its marks.
assert 6+1+3+1+1==12 and 6+1+2+2+1==12
print("Both same-clock lost pivots, zero-group mirror cofactor, and regrouped tail residual exact.")
