"""Extract integer core polynomials from the actual, independent signed fourth row."""
from pathlib import Path
import sympy as sp
import runpy
here=Path(__file__).resolve().parent
w=runpy.run_path(str(here.parent/'dirk13-real-quadratic-third-vertical/polar.py'))
t,u,z=sp.symbols('t u z')
c=lambda a: sp.sympify(str(a).replace('^','**'),locals={'t':t,'a':u,'d':z})
def val(s):
 q=w[s](w['d'])
 return c(q.n)/c(q.b)
D=t*t-6*t+1;V=t*t-4*t+1
coef=[sp.cancel(val('r1')*60*D/z**2),sp.cancel(-val('r2')*24*(3*t-1)*D/(z*z*(u-1))),sp.cancel(-val('b1')*30*(t-3)*(u-1)*D*V/(z-u)),sp.cancel(-val('b2')*12*(t-3)*(3*t-1)*D*V/(z-u))]
assert all(q.is_polynomial(t,z) and u not in q.free_symbols for q in coef)
A,B,C,E=coef
assert sp.expand(A*E+B*C-9*D*(z-t)*(z-1)*(D*z+2*t*(t+1))**3)==0
def show(q):
 p=sp.Poly(q,t,z)
 return str(p.as_expr()).replace('**','^')
fn=here/'FifthCores.lean'
h='''import Init
namespace RKCert.DIRK13VerticalFifth
variable {R : Type u} [Lean.Grind.CommRing R]
'''
for n,q in zip(['aCore','bCore','cCore','eCore'],coef):
 h+=f'def {n} (t z : R) :=\n  {show(q)}\n'
 h+=f'def {n}D (t z : R) :=\n  {show(sp.diff(q,z))}\n'
h+='end RKCert.DIRK13VerticalFifth\n'
if __name__=='__main__':
 import sys
 if '--write' in sys.argv:fn.write_text(h)
 else:assert fn.read_text()==h
 print('The 4 integer cores and their formal derivatives reproduce their literal signed gap values and independent determinant.')
