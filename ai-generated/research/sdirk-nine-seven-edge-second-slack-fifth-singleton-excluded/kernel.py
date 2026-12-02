from pathlib import Path
import certify,sys
name='SDIRK9FreeSecondSlackFifth';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
def go():
 s='''module

public import Init

set_option maxRecDepth 16384

/-! Two complete-place, degree-72 x-projection coprimality receipts.
    The original physical flag transport and guarded reductions are proved in the companion text. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FreeSecondSlackFifth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def testBlock (p lo : Nat) (f g a b : List Nat) : Bool :=
  (List.range 8).all fun j =>
    let x := lo+j
    (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
 for p,(a,b,u,v)in certify.proofs(False):
  assert len(a)==len(b)==73 and max(len(u),len(v))<=72
  for key,w in zip('fgab',(a,b,u,v)):s+=f'def {key}{p} : List Nat := {w}\n'
  for j in range(18):s+=f'theorem fibre{p}_{j} : testBlock {p} {8*j} f{p} g{p} a{p} b{p} = true := by decide\n'
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('two original full-degree 72+72 projection Bezout sums; 36 blocks cover 144 points per field, nominal polynomial degree at most 143')
if __name__=='__main__':go()
