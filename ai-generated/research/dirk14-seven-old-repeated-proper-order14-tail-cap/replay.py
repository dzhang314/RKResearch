"""Exact symbolic arithmetic in the true last-three-column proof."""
from sympy import symbols,integrate,factor,cancel
T,a,y,z=symbols("T a y z")
def I(p,X):return integrate(p,(T,0,X))
Q2=(T-z)*(T-y)
assert factor(I(Q2,z))==z*z*(3*y-z)/6
sol=3*y
assert factor(I(Q2,z).subs(z,sol))==0
muZ=factor((I(T-z,z)/(y-z)).subs(z,sol))
defectZ=factor((-I(T*Q2,z)).subs(z,sol))
muA=factor((I((T-a)*(T-z),a)/((y-a)*(y-z))).subs(z,sol))
defectA=factor((-I((T-a)*(T-z)*(T-y),a)).subs(z,sol))
assert muZ==9*y/4 and defectZ==9*y**4/4
assert cancel(muA+a*a*(9*y-a)/(12*y*(y-a)))==0
assert cancel(defectA-a*a*(a*a-8*a*y+18*y*y)/12)==0
E=defectA*muZ-defectZ*muA
assert cancel(E-3*a*a*y*(3*y-a)**3/(16*(y-a)))==0
s=symbols("s")
assert factor((1-s)*(s*s-8*s+18)+(9-s))==factor((3-s)**3)
print("Exact quadratic penultimate contact forces z=3y for positive z.")
print("Exact actual top-three cross factor: 3 a^2 y (3y-a)^3 / (16 (y-a)).")
