"""Every finite quotient unit gets a polynomial Bezout identity; identical phases may share a receipt."""
from pathlib import Path
from flint import nmod_poly as P
import json,sys
name='SDIRK9ThirdFourthSinkMatch';root=Path(__file__).resolve().parent;dest=root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
def make():
 s='''module

public import Init

set_option maxRecDepth 32768

/-! Every nonconstant residue-field veto has a finite polynomial Bézout receipt.
    The physical projection and field transfer are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFourthSinkMatch
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
 seen={};n=0;references=0
 for ps,cases in sorted(json.loads((root/'joint.json').read_text()).items(),key=lambda q:int(q[0])):
  p=int(ps)
  lead=json.loads((root/'projection.json').read_text())[ps]['lead']
  for t in cases['parts']+[{'f':lead[0],'unit':lead[1]}]:
   f=P(t['f'],p);g=P(t['unit'],p);references+=1
   # Divide by the explicitly checked nonzero leading coefficient only in the residue field.
   assert not g.is_zero();g*=pow(int(g.leading_coefficient()),-1,p);key=(p,tuple(map(int,f)),tuple(map(int,g)))
   if key in seen:continue
   h,a,b=f.xgcd(g);assert h.is_one()and a*f+b*g==h;d=max((a*f).degree(),(b*g).degree(),0);assert d<p
   j=len(seen);seen[key]=j
   for k,v in zip('fgab',(f,g,a,b)):s+=f'def {k}{j} : List Nat := {list(map(int,v))}\n'
   for lo in range(0,d+1,8):
    sz=min(8,d+1-lo);s+=f'theorem unit{j}_{lo} : window {p} {lo} {sz} f{j} g{j} a{j} b{j} = true := by decide\n';n+=1
 s+='end RKCert.Portable.'+name+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print(references,'physical quartic or global leading-unit pairs;',len(seen),'distinct normalized polynomial Bezout receipts;',n,'bounded evaluation blocks (complete product degrees, each < its prime)')
if __name__=='__main__':make()
