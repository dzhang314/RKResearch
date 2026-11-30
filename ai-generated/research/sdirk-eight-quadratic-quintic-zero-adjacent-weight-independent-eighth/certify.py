"""Export the four original ordinary-node determinant receipts and a separately imported Lean gate."""
from linear import *
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import TR,assemble
import os
def main():
 for p,t,u in ((1031,279,316),(1129,203,238)):
  for name in ('star','arithmetic'):
   n,records=allbase(name,p,t,u,test);assemble(p,n,records,name,'augmentedOrderEight')
 s='''module

public import Init

/-! Two original-field triangular stages, full rank and grade-eight mixed determinant for the zero-adjacent quintic. -/
public section
namespace RKCert.Portable.SDIRK8QuinticZeroAdjacentWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=10 ∧ h.length≤9 ∧ u.length≤9 ∧ v.length≤9 ∧ a.length≤19) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (22*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 for (p,n,c),l in sorted(TR.items()):
  name=n+('Main' if p==1031 else 'Control')
  for i,z in zip('fhuva',l):s+='def '+name+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+name+'AugmentedOrderEight : gate '+str(p)+' '+' '.join(name+i for i in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.SDIRK8QuinticZeroAdjacentWeightIndependentEighth\nend\n'
 f=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8QuinticZeroAdjacentWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
 print('four base-degree-nine component-norm vectors, including full head guards and complete mixed-moment nonzero augmented determinants',len(s),flush=True)
if __name__=='__main__':main()
