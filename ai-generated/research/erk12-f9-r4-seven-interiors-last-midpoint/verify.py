"""Exact primitive line in the true terminal-midpoint boundary economy."""
import sympy as S
Y=S.symbols('Y'); m=S.Rational(1,2)
J=Y*(1-Y)
F0=J**2/2;F1=J**2/2-4*J**3/3
R=S.cancel(F1.subs(Y,m)/F0.subs(Y,m))
assert R==S.Rational(1,3)
assert S.expand(F1-R*F0-J**2*(2*Y-1)**2/3)==0
w=S.symbols('w')
assert S.factor((F1-R*F0).subs(Y,w))==w**2*(w-1)**2*(2*w-1)**2/3
print('Literal final midpoint makes penultimate U6 column zero; exact midpoint-zero primitive has only 0, 1/2, 1 as roots.')
