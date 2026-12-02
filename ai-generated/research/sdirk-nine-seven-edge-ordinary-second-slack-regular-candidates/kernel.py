from pathlib import Path
import json,sys
from fractions import Fraction as F
import real
n='SDIRK9SecondSlackRealCandidates';home=Path(__file__).resolve().parent
def build():
 d=json.loads((home/'candidate-data.json').read_text());qr=real.allroots(d['D'],8);zr=real.allroots(d['norm'],256);scale=2**72
 s='''module

public import Init

/-! Finite exact interval sign and split cubic receipts for the ordinary second-slack candidate cap. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9SecondSlackRealCandidates
set_option maxRecDepth 2500
structure Ival where
  lo : Int
  hi : Int
def ic (a : Int) : Ival := ⟨a,a⟩
def addI (a b : Ival) : Ival := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mulI (a b : Ival) : Ival :=
  let t := a.lo*b.lo; let u := a.lo*b.hi; let v := a.hi*b.lo; let w := a.hi*b.hi
  ⟨min (min t u) (min v w),max (max t u) (max v w)⟩
def powerI (a : Ival) : Nat → Ival
  | 0 => ic 1
  | n+1 => mulI (powerI a n) a
def terms (cs : List (Int × Nat × Nat)) (q z : Ival) : Ival :=
  cs.foldl (fun s t => addI s (mulI (ic (t.1*(2^(72*(4-t.2.1-t.2.2)) : Int)))
    (mulI (powerI q t.2.1) (powerI z t.2.2)))) (ic 0)
def aTerms : List (Int × Nat × Nat) := [(4,2,1),(-16,2,0),(2,1,2),(-20,1,1),(48,1,0),(-4,0,2),(24,0,1),(-16,0,0)]
def bTerms : List (Int × Nat × Nat) := [(20,2,1),(-16,2,0),(10,1,2),(-68,1,1),(48,1,0),(-4,0,2),(24,0,1),(-32,0,0)]
def signOK (q z : Int) (keep : Bool) : Bool :=
  let Q : Ival := ⟨q,q+1⟩; let Z : Ival := ⟨z,z+1⟩
  let a := terms aTerms Q Z; let b := terms bTerms Q Z; let u := mulI a (addI a b)
  if keep then decide (0 < u.lo) else decide (u.hi < 0)
def hor (cs : List Nat) (x p : Nat) : Nat := cs.foldr (fun h y => (h+x*y)%p) 0
'''
 flags=[]
 for j,z in enumerate(zr):
  keys=[i for i,q in enumerate(qr)if (lambda v:v[0]<=0<=v[1])(real.bi(d['cubic'],q,z))]
  assert len(keys)==1;q=qr[keys[0]];a=real.bi(d['shape_m'],q,z);b=real.bi(d['shape_const'],q,z);sg=real.prod(a,real.add(a,b));keep=sg[0]>0;flags.append(keep)
  s+=f'theorem box{j} : signOK ({int(scale*q[0])} : Int) ({int(scale*z[0])} : Int) {str(keep).lower()} = true := by decide\n'
 assert sum(flags)==18
 for p,q in [(1039,284),(1163,598)]:
  def cv(w):
   f=F(w);return f.numerator*pow(f.denominator,-1,p)%p
  cs=[sum(cv(x)*pow(q,i,p)for i,x in enumerate(v))%p for v in d['cubic']]
  ys=[z for z in range(p) if not sum(c*pow(z,i,p)for i,c in enumerate(cs))%p]
  assert len(ys)==3 and cs[-1]
  s+=f'theorem roots{p} : ({ys} : List Nat).all (fun z => hor {cs} z {p} == 0) = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';dest=home.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit' in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('20 exact donor signs on rational boxes and two full-degree split cubic grids verified')
if __name__=='__main__':build()
