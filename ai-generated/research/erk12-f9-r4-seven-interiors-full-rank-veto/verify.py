"""Exact earliest primitive calculations for the distinct full-rank branch."""
import sympy as S
Y=S.symbols('Y');p,s=S.symbols('p s',nonzero=True)
I=lambda f,t:S.integrate(f,(Y,0,t))
f=Y*(Y-p)*(Y-p/2)
assert S.factor(I(f,p))==0
assert S.expand(I(f,s)-s**2*(s-p)**2/4)==0
F=Y*(Y-p)
assert S.expand(I(F,s)-s**2*(2*s-3*p)/6)==0
assert S.expand(I(Y*F,s)-s**3*(3*s-4*p)/12)==0
assert S.solve([2*s-3*p,3*s-4*p],[s,p])==[]
print('True second-primitive separation and incompatible full-rank second-row roots.')
