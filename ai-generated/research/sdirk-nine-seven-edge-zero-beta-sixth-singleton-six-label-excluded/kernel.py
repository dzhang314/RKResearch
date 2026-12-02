import contextlib,io,sys
from pathlib import Path
import direct
n='SDIRK9SixthSixLabels';home=Path(__file__).resolve().parent;dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def build():
 s='''module

public import Init

/-! The three fixed roots and seven actual nonzero guard readings on the six-label nodal carrier. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SixthSixLabels
def hor (cs : List Nat) (x p : Nat) := cs.foldr (fun c a => (c+x*a)%p) 0
'''
 for p,q in [(383,311),(1151,37)]:
  with contextlib.redirect_stdout(io.StringIO()):_,N,pt,gs,fixed=direct.test(p,q)
  s+=f'theorem guard{p} : ({pt} : List Nat).map (fun t => hor {N} t {p}) = {gs} ∧ ({gs} : List Nat).all (· != 0) = true := by decide\n'
  s+=f'theorem fixed{p} : ({fixed} : List Nat).all (fun t => hor {N} t {p} == 0) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert s==dest.read_text()
 print('two complete seven-guard and three-fixed-root Horner grids')
if __name__=='__main__':build()
