"""Exact rational and symbolic recheck of the mixed source and rank gates."""
from fractions import Fraction as Q
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import sympy as S
p=Path(__file__).resolve().parents[1]/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
k=spec_from_file_location('actual_F9_profile',p);V=module_from_spec(k);k.loader.exec_module(V)
V.verify()
for t in V.levels[6]:
    h=V.rho(t); q=V.rho((t,()))
    b=V.rdiff(q,[Q(0)]+V.I(h)[:7])
    assert all(not V.subst(b,x)for x in (Q(0),Q(1,2),Q(1)))
X,r,p=S.symbols('X r p',nonzero=True)
B=X*(X-r)
a=lambda x,k:x**(k+3)/S.Integer(k+3)-r*x**(k+2)/S.Integer(k+2)
D=S.Matrix([[a(x,k)for k in (0,1)]for x in (p,r)]).det()
assert S.factor(D-p*p*r**3*(p-r)**2/24)==0
assert S.simplify(4*p*a(p,0)-S.Rational(16,3)*a(p,1)+2*p**3*r/9)==0 # no common first-row zero
J=X*(1-X)
H=J*(1-2*X)
assert S.expand(S.diff(J**2/2,X)-H)==0
assert S.expand(S.diff(J**2/2-4*J**3/3,X)-H*(2*X-1)**2)==0
assert S.expand(J**2/2-4*J**3/3-J**2/6-J**2*(2*X-1)**2/3)==0
print('20 literal mixed original-source pairs in U8; exact first-read determinants and positive Gram primitives.')
