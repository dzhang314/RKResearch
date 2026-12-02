"""Exact truthful first-copy guards, especially the 3- and 4-donor placements."""
from sympy import Rational as Q, symbols, factor, integrate, resultant
Y,s,u,z,t,c,Z=symbols('Y s u z t c Z')
A=Y*(Y-1)*(Y-s)
I=integrate(A,(Y,0,z))
J=integrate(I,(z,0,z))
assert factor(integrate((Y-u)*A,(Y,0,z))-(z-u)*I+J)==0
assert factor(J-z**3*(3*z*z-5*(1+s)*z+10*s)/60)==0
print('three donors: exact integration-by-parts forces zero actual third tap')
F=12-8*Z*(3-c)+Z*Z*(3-c)*(4-c)
G=20-10*Z*(4-c)+Z*Z*(4-c)*(5-c)
assert factor(resultant(F,G,c)-16*Z**4*(Z-1)**3)==0
assert factor(resultant(F,G,Z)+16*c*c*(c-4)*(c+1))==0
beta=z*z/2
alpha=z**3/3-3*t*beta
v3=3*t*alpha+6*t*t*beta-z**4/4
assert factor(v3+z*z*((z-2*t)**2+2*t*t)/4)==0
print('four donors: exact two second differences force collision; original c=2 strictly signed')
