from pathlib import Path
import sys,certify
name='SDIRK9ThirdZeroBetaDirtyFourth'
dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
s='''module

public import Init

/-! Finite polynomial Bézout identities and endpoint guards for the two free second anchors. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFourth
def val (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bez (p : Nat) (f g a b : List Nat) : Bool :=
  (List.range 8).all fun x => (val f x p * val a x p + val g x p * val b x p)%p == 1
'''
for p,rows,c,h in certify.run(False):
 for i,(f,g,a,b) in enumerate(rows):
  assert max(len(f)+len(a)-2,len(g)+len(b)-2)<8
  s+=f'theorem coprime{p}_{i} : bez {p} {f} {g} {a} {b} = true := by decide\n'
 s+=f'theorem endpoint{p} : val {rows[0][1]} {c} {p} = {h} := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n'
if '--emit' in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('six complete degree-bounded polynomial identities and two nonzero Hankel endpoint receipts')
