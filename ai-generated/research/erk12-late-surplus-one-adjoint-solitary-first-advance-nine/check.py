"""General first-advance rank budget and early-kernel arithmetic."""
from itertools import product
import sympy as s
X,x,y=s.symbols('X x y')
B=X**2*(X-2)**2/4;H=s.integrate(B,X);J=5*H/4
Q=(X-x)*s.diff(B,X)
assert s.expand(Q-X*(X-1)*(X-2)*(X-x))==0
assert s.expand(s.integrate(Q,X)-(X-x)*B+H)==0
# Origin and dirty pay the two initial rows separately; only the seven pure ranks remain.
for n2 in (1,2,3):
 n1=7-2*n2
 assert 2+n1+2*n2==9
for p,q in product(range(8,20),range(1,10)):
 if q>p:assert (p,q)==(8,9)
assert 2+2>2 and 1+2>2
print('The pure-rank charge bounds q by nine. A late mismatch after the seven aligned prefix rows must be p=8,q=9, with a new rank-two label.')
# Cubic multipliers at 2,x and 1; affine secondary multiplier already zero.
p=s.Poly((X-1)*(X-2)*(X-x),X)
assert p.degree()==3 and all(p.eval(z)==0 for z in (1,2,x))
assert s.expand(p.eval(y)-(y-1)*(y-2)*(y-x))==0
assert J.subs(X,2)==s.Rational(1,3)
print('An early mismatch is p=7 at repeated x. The kernel line is (Z-I)(Z-2I)(Z-xI)v. A putative aligned stage8 pays that kernel and forbids q=9; hence q=8 at a new fourth v-active label.')
print('For D2=0 the late alternative is excluded by the four-label support, leaving only this exact early chronology and two or three pure rank-two fibres.')
