"""Export the four original ordinary-node determinant receipts and a separately imported Lean gate."""
from fiber import *
sys.path.append(str(Path(__file__).resolve().parent.parent/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import TR,assemble
import os
def main():
 for p,t,u in ((1031,558,316),(1783,158,191)):
  for name in ('star','arithmetic'):
   base(name) if p==1031 else None
   n,records=ctrl(name,p,t,u);assemble(p,n,records,name,'markedFourthNodal')
 s='''module

public import Init

/-! Whole true fourth and 64 terminal fibers, with the deflated ordinary quintic cofactor. -/
public section
namespace RKCert.Portable.SDIRK8MixedQuinticFourthHoleWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=4 ∧ h.length≤3 ∧ u.length≤3 ∧ v.length≤3 ∧ a.length≤7) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (10*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 for (p,n,c),l in sorted(TR.items()):
  name=n+('Main' if p==1031 else 'Control')
  for i,z in zip('fhuva',l):s+='def '+name+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+name+'DeflatedCofactor : gate '+str(p)+' '+' '.join(name+i for i in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.SDIRK8MixedQuinticFourthHoleWeightIndependentEighth\nend\n'
 f=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8MixedQuinticFourthHoleWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
 print('four complete marked-fourth cubic component units, including finite fifth and true nodal determinant',len(s),flush=True)
if __name__=='__main__':main()
