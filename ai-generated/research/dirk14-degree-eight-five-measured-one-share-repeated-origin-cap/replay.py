import sympy as S
T,s,y,z=S.symbols("T s y z")
J=lambda p,v:S.integrate(p,(T,0,v))
assert S.expand(J((T-s)**2*(T-y),y)+y**2*((y-2*s)**2+2*s*s)/12)==0
assert S.expand(J(T*(T-s)*(T-y),y)-y**3*(2*s-y)/12)==0
assert S.expand(S.Matrix([[s,y],[s*s,y*y]]).det()-s*y*(y-s))==0
print("True first singleton needs the earlier live origin; the two pooled origin powers resolve the live proper taps.")
p=(T-y)*(T-z)
assert S.factor(J(p,z)*J(T*p,y)-J(T*p,z)*J(p,y))==-y*y*z*z*(y-z)**3/24
print("Before the second physical origin, the two original off primitive pairs cannot have proportional taps.")
