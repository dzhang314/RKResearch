"""Exact constants in the seven-clock Jacobi-pencil parameter restriction."""
from fractions import Fraction as Q
import sympy as s
Z=s.symbols('Z')
D6=s.Poly(s.diff(s.legendre(7,Z),Z),Z).monic()
D5=s.Poly(s.diff(s.legendre(6,Z),Z),Z).monic()
assert s.expand((1-Z**2)*D6.diff().as_expr()+6*Z*D6.as_expr()-s.Rational(48,13)*D5.as_expr())==0
R=D5.as_expr()/D6.as_expr()
assert R.subs(Z,1)==s.Rational(13,8)
assert s.diff(R,Z).subs(Z,1)==-s.Rational(91,16)
brackets=[(Q(209,1000),Q(210,1000)),(Q(591,1000),Q(592,1000)),(Q(871,1000),Q(872,1000))]
for lo,hi in brackets:
 assert D6.eval(lo)*D6.eval(hi)<0
# Evenness and the six disjoint brackets certify all roots.
assert D6.as_expr().subs(Z,-Z)==D6.as_expr()
lower=[Q(63,100),Q(56,100),Q(40,100)]
for (_,hi),v in zip(brackets,lower):
 assert v**3 < Q(13,48)*(1-hi**2)
gaps=[2*brackets[0][1],brackets[1][1]-brackets[0][0],brackets[2][1]-brackets[1][0]]
for gap,w in zip(gaps,[2*lower[0],lower[0]+lower[1],lower[1]+lower[2]]):
 assert gap**2 < Q(9,100)*w**3
assert Q(9,100)<Q(16,91)
print('Jacobi residues, endpoint derivatives, and all five interior pair bounds verified exactly')
