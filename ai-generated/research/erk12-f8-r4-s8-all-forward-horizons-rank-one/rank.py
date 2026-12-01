"""Original low-rank active-origin fourth obstruction, with exact real factor."""
import sympy as s
Y,l,t,z=s.symbols('Y ell T z')
F=s.Rational
I=lambda p,a:s.integrate(p,(Y,0,a))
def eq(x):
    assert s.factor(x)==0
p=Y*(Y-l)
eq(I(p,t)*I(Y*p,l)-I(Y*p,t)*I(p,l)-l**3*t*t*(t-l)**2/24)
g=p*(Y-t)
eq(I(g,l)*I(Y*g,t)-I(g,t)*I(Y*g,l)+l**3*t**3*(t-l)**3/120)
C=t*t-4*t+1
Z=-t*(t+1)/C
U=t**3*(2-t)/(2*t-1)
Q=t**3*(t-2)*(t+1)**2*(5*t*t-14*t+5)/C**4
E=lambda v:s.Matrix([[v**i for i in range(1,4)]])
J=lambda v:s.Matrix([[v**(i+1)/F(i+1) for i in range(1,4)]])
Ut=E(t)-U*E(s.S.One)
Uz=E(Z)-Q*E(s.S.One)
V0=(t*J(s.S.One)-J(t)/U)/(t-1)
B=s.Matrix.vstack(Ut,Uz,V0)
formula=t**4*(t-1)**3*(t+1)**2*(t*t-t+1)/(4*C**4)
eq(B.det(method='domain-ge')-formula)
eq(t*t-t+1-(t-F(1,2))**2-F(3,4))
print('original origin-second and origin-third paired integral determinants checked')
print('original fourth minor on Y,Y^2,Y^3:',s.factor(formula))
print('strict real factor (T-1/2)^2+3/4; no real zero-fourth compatibility')
