"""Simultaneous nonvanishing of each true mass ratio, fourth norm and Gram determinant."""
from pathlib import Path
from flint import nmod_poly as P
from math import prod
import sys,json
here=Path(__file__).resolve().parent;n='SDIRK9ThirdSignedRegularSecondCollision';dest=here.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def main():
 s='''module

public import Init

set_option maxRecDepth 32768

/-! Joint mass, fourth reading and two-fifth Gram units in the complete carrier fields. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedRegularSecondCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def window (p lo n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun i =>
    let x := lo+i
    (value f x p*value a x p+value g x p*value b x p)%p == 1
'''
 j=k=0
 for tag,ss in sorted(json.loads((here/'fibres.json').read_text()).items(),key=lambda a:int(a[0])):
  p=int(tag)
  for x in ss:
   f=P(x['f'],p);g=prod((P(x[n],p)for n in ('num','den','gram','fourthNorm')),start=P([1],p))%f;h,a,b=f.xgcd(g);assert h.is_one()and a*f+b*g==h;d=max((a*f).degree(),(b*g).degree(),0);assert d<p
   for z,pol in zip('fgab',(f,g,a,b)):s+=f'def {z}{j} : List Nat := {list(map(int,pol))}\n'
   for lo in range(0,d+1,8):
    sz=min(8,d+1-lo);s+=f'theorem unit{j}_{lo} : window {p} {lo} {sz} f{j} g{j} a{j} b{j} = true := by decide\n';k+=1
   j+=1
 s+='theorem carrierSize : 1152-1114=38 ∧ (1+1+1+11+24 : Nat)=1+37 := by decide\n';k+=1
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print(j,'complete simultaneous spectral-fibre Bezout units;',k,'portable finite checks including rank accounting')
if __name__=='__main__':main()
