"""Exact negative old scale and guarded real eight-row old copy bank."""
import runpy
from pathlib import Path
from types import FunctionType

from sympy import Poly, Rational as Q, cancel, symbols

a,x=symbols("a x")
L=(7*a*a-7*a+2)
R=(2*a*a-7*a+7)
assert cancel(a**4*R-L-(a-2)*(a-1)*(a+1)*(2*a-1)*(a*a-a+1))==0
assert cancel(a**6*L-a**4*R-7*a**4*(a-1)*(a**3+1))==0
G=x**6-3*x**5+Q(45,13)*x**4-Q(25,13)*x**3+Q(75,143)*x*x-Q(9,143)*x+Q(1,429)
D=Poly(G,x)
assert D.count_roots(0,1)==6 and D.gcd(D.diff()).degree()==0
assert cancel(G-G.subs(x,1-x))==0
p=Poly(81*G-11*G.subs(x,3*x),x)
lo,hi=Q("-.080"),Q("-.079")
assert p.eval(lo)*p.eval(hi)<0 and p.count_roots(lo,hi)==1

RESEARCH=Path(__file__).resolve().parent.parent
m=runpy.run_path(str(RESEARCH/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
A=m["A"]
Box=m["root"](m["Poly"]([m["B"](b)for b in reversed(p.all_coeffs())]),
              "-.080","-.079",65)
assert Box<0
old=m["old_guard"]
def chosen_old_z(p,lo,hi,prec):
    assert (lo,hi)==("1.54","1.555")
    return m["root"](p,"1.871","1.874",prec)
apply_old=FunctionType(old.__code__,{**old.__globals__,"root":chosen_old_z})
old_z=apply_old(A(3),Box,[A(1)/2])
assert 1<1-Box<1-3*Box
assert abs(m["Poly"](m["momj"])(Box))>A("0.0001")
print("strict real negative scale root for a=3:",Box.str(14,radius=False))
print("two old shape sites strictly above 1:",*((1-k*Box).str(14,radius=False)for k in (1,3)))
print("actual old z, live root/copy/restore/rank guards and 200 rooted enclosures:",old_z.str(14,radius=False))
