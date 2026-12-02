"""Bezout identity for the pooled four-site quartic at each entire joint eta component."""
from pathlib import Path
from flint import nmod_poly as P
import json,sys
here=Path(__file__).resolve().parent;n='SDIRK9ThirdSignedZeroSecondCollision';dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def make():
 s='''module

public import Init

/-! Polynomial Bezout receipts on the complete joint residue fields only. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroSecondCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def check (p n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun x => (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
 j=0
 for sk,cap in sorted(json.loads((here/'controls.json').read_text()).items(),key=lambda v:int(v[0])):
  p=int(sk)
  for ent in cap['eta']:
   f=P(ent['f'],p);g=P(ent['unit'],p);h,a,b=f.xgcd(g);assert h.is_one()and f*a+g*b==h
   k=1+max((f*a).degree(),(g*b).degree(),0);assert k<=p
   for key,pol in zip('fgab',(f,g,a,b)):s+=f'def {key}{j} : List Nat := {list(map(int,pol))}\n'
   s+=f'theorem phase{j} : check {p} {k} f{j} g{j} a{j} b{j} = true := by decide\n';j+=1
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print(j,'complete joint-field polynomial Bezout receipts for the original pooled four-site signed quartic')
if __name__=='__main__':make()
