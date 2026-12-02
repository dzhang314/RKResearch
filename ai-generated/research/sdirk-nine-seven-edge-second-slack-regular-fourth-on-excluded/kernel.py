"""Regenerate the actual finite controls; these are not premises of the two original-field tests."""
import contextlib,io,sys
from pathlib import Path
import direct
n='SDIRK9SecondSlackFourthOnSquare';here=Path(__file__).resolve().parent;dst=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! Two complete split quadratics and four actual undivided square readings. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackFourthOnSquare

def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun h y => (h+x*y)%p) 0
def squareReading (rows : List (Nat × Nat)) (w p : Nat) : Nat :=
  let d₁ := rows.foldl (fun n v => n+v.1*v.2) 0
  let d₂ := rows.foldl (fun n v => n+v.1*v.2*v.2) 0
  (d₁*d₁+w*d₂)%p
'''
 for p,q,z,m in [(1039,284,21,718),(1163,598,561,1065)]:
  with contextlib.redirect_stdout(io.StringIO()):r=direct.test(p,q,z,m)
  _,_,_,_,Q,roots,*_=r[0];a,b=roots
  s+=f'theorem split{p} : ({Q[-1]} : Nat) % {p} ≠ 0 ∧ {a} ≠ ({b} : Nat) ∧ hor {Q} {a} {p} = 0 ∧ hor {Q} {b} {p} = 0 := by decide\n'
  for *_,x,y,wr,dd,w4,v in r:
   pairs='['+', '.join('('+str(ww)+','+str(d)+')'for ww,d in zip(wr,dd))+']'
   s+=f'theorem square{p}_{x} : squareReading {pairs} {w4} {p} = {v} ∧ ({v} : Nat) ≠ 0 := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dst.write_text(s)
 else:assert dst.read_text()==s
 print('two complete distinct quadratic pairs; four true undivided square residues checked')
if __name__=='__main__':build()
