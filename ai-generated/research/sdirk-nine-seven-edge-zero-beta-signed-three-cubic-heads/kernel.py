from pathlib import Path
import sys,json
from fractions import Fraction as F
n='SDIRK9ZeroBetaCubicHeads';home=Path(__file__).resolve().parent;dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean');d=json.loads((home/'candidate-data.json').read_text())
def go():
 s='''module

public import Init

/-! Primitive norm bracket signs and the simple original diagonal/cubic places. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaCubicHeads
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
def hom (cs : List Int) (a b : Int) : Int :=
  ((cs.reverse.foldl (fun (t : Int × Int) (u : Int) => (t.1*a+u*t.2,t.2*b)) (0,1)).1)
'''
 s+=f'def norm : List Int := {d["norm"]}\n'
 for i in range(4):
  ls=[]
  for a,b in d['real_boxes'][4*i:4*i+4]:
   x,y=F(a),F(b);ls.append(f'hom norm ({x.numerator}) {x.denominator} * hom norm ({y.numerator}) {y.denominator} < 0')
  s+=f'theorem signs{i} : '+' ∧\n  '.join(ls)+' := by decide\n'
 for p,q,z in [(263,108,209),(457,314,102)]:
  cv=[sum(v*pow(q,i,p)for i,v in enumerate(row))%p for row in d['cubic']];DD=[v%p for v in d['D']]
  checks=[]
  for pol,h in [(DD,q),(cv,z)]:
   der=[i*v%p for i,v in enumerate(pol)][1:];checks.extend([f'(hom ({pol} : List Int) {h} 1)%{p} = 0',f'(hom ({der} : List Int) {h} 1)%{p} ≠ 0'])
  s+=f'theorem place{p} : '+' ∧\n  '.join(checks)+' := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert s==dest.read_text()
 print('16 disjoint original primitive polynomial opposite-sign brackets and both simple cubic/diagonal place receipts')
if __name__=='__main__':go()
