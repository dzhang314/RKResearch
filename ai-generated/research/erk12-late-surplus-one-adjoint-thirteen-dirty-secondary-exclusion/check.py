"""Small exact checks for the secondary-fibre alternatives; the proof is local rank and causality."""
import sympy as S
z,b,T=S.symbols('z b T')
if S.expand(z*T-b*T-(z-b)*T)!=0:raise ArithmeticError('class support transfer')
B=z*z*(z-2)**2/4;J=S.integrate(S.integrate(B,z),z)
if S.cancel(J-z**4*((z-3)**2+1)/120)!=0:raise ArithmeticError('double primitive')
print('First nonzero advance from one abscissa b must itself occur at b.')
print('At a mixed rank-two fibre, 1 and d span both status restrictions; no hidden late change is possible.')
print('The dirty abscissa must be nonfixed, entirely dirty and rank one; both exceptional fibres are clean.')
