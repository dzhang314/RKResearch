from pathlib import Path
import sys,certify
n='SDIRK9ThirdDirtyFourth';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s='''module

public import Init

/-! Complete residue coprimality/endpoints for the k=3 two-anchor obstruction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdDirtyFourth
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def bez (p : Nat) (f g a b : List Nat) : Bool :=
  (List.range 6).all fun x => (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
for p,pairs in certify.run(False):
 for j,ps in enumerate(pairs):
  a,b,u,v=ps;assert max(len(a)+len(u)-2,len(b)+len(v)-2)<6
  s+=f'theorem co{p}_{j} : bez {p} {a} {b} {u} {v} = true := by decide\n'
 q,I,c,vs={191:(138,11,32,[118,51,72]),233:(35,12,105,[133,74,118])}[p];assert I==7*q%p and c==3*q%p
 for j,(f,x,v)in enumerate([(pairs[0][0],I,vs[0]),(pairs[1][0],c,vs[1]),(pairs[1][0],I,vs[2])]):
  assert v%p;s+=f'theorem end{p}_{j} : value {f} {x} {p} = {v} := by decide\n'
s+='end RKCert.Portable.'+n+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('four full polynomial Bezout receipts and six normalized nonzero boundary evaluations')
