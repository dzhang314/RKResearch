from pathlib import Path
import runpy,sys
import sympy as sp
here=Path(__file__).resolve().parent
w=runpy.run_path(str(here.parent/'dirk13-vertical-fourth-gate-native/gen-fifth-core.py'))
A,B,C,E=w['coef'];t=w['t'];x=w['z'];D=w['D'];theta=D*x+2*t*(t+1)
show=w['show']
out='''import Init
namespace RKCert.DIRK13FifthCalibration
variable {R : Type u} [Lean.Grind.CommRing R]
'''
for name,q in [('pivotA',(D**3*x**2*A+8*(t+1)*t**2*C)/theta),('pivotB',(D**3*x**2*B-8*(t+1)*t**2*E)/theta)]:
 q=sp.cancel(q);assert q.is_polynomial(t,x)
 out+=f'def {name} (t z:R):=\n  {show(q)}\n'
for n,q in [('C',C),('E',E)]:
 for j in range(3):
  out+=f'def c{n}{j} (t:R):=\n  {show(q.coeff(x,j))}\n'
out+='end RKCert.DIRK13FifthCalibration\n'
fn=here/'PivotCoeffs.lean'
if '--write' in sys.argv:fn.write_text(out)
else:assert fn.read_text()==out
print('Two fourth-site polynomial divided differences and both quadratic head-gap coefficient vectors exactly reproduced.')
