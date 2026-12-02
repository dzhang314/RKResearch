from pathlib import Path
import certify,sys
name='SDIRK9SixthSingletonElimination';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
def go():
 s='''module

public import Init

set_option maxRecDepth 8192

/-! Two complete-place, degree-45 x-projection coprimality receipts.
    The original physical flag transport and guarded reductions are proved in the companion text. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SixthSingletonElimination
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def testBlock (p lo : Nat) (f g a b : List Nat) : Bool :=
  (List.range 10).all fun j =>
    let x := lo+j
    (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
 for p,(a,b,u,v)in certify.proofs(False):
  assert len(a)==len(b)==46 and max(len(u),len(v))<=45
  for key,w in zip('fgab',(a,b,u,v)):s+=f'def {key}{p} : List Nat := {w}\n'
  for j in range(9):s+=f'theorem fibre{p}_{j} : testBlock {p} {10*j} f{p} g{p} a{p} b{p} = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('two original full-degree 45+45 projection Bezout sums; 18 blocks cover 90 points per field, nominal polynomial degree at most 89')
if __name__=='__main__':go()
