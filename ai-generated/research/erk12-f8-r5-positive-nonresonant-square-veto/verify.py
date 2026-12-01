"""Exact old-bank mismatch moments and regular square obstruction determinant."""
import sympy as S
Y=S.symbols('Y')
r,s=S.symbols('r s',nonzero=True)
P=Y*(Y-r)
I=lambda x:S.integrate(P,(Y,0,x))
assert S.cancel(I(r)+r**3/6)==0
assert S.cancel(I(s)-s**2*(2*s-3*r)/6)==0
D=S.Matrix([[I(r),I(s)],[(1-r)*I(r),(1-s)*I(s)]]).det()
assert S.factor(D-(r-s)*I(r)*I(s))==0
assert S.factor(D).subs(s,3*r/2)==0
assert S.factor(D)==r**3*s**2*(r-s)*(3*r-2*s)/36
print('Two genuine mismatch gates independent exactly off resonance; no inverse-mass assumption.')
