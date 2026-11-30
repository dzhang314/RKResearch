"""Export the four original ordinary-node determinant receipts and a separately imported Lean gate."""
from cross_receipts import *
import os
def main():
 for p in (65537,65521):
  for i in (0,1):check(i,p)
 s='''module

public import Init

/-! True arithmetic-head fifth-cross-zero seam, genuine quiet eighth; no equality of original rear weights. -/
public section
namespace RKCert.Portable.SDIRK8ArithmeticCrossWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide ((f.length=3 ∨ f.length=5) ∧ h.length≤4 ∧ u.length≤4 ∧ v.length≤4 ∧ a.length≤9) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (12*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
 for (p,n,c),l in sorted(TR.items()):
  name=n+('Main' if p==65537 else 'Control')
  for i,z in zip('fhuva',l):s+='def '+name+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+name+'LiteralFifth : gate '+str(p)+' '+' '.join(name+i for i in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.SDIRK8ArithmeticCrossWeightIndependentEighth\nend\n'
 f=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8ArithmeticCrossWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
 else:assert f.read_text()==s
 print('four full true-fifth determinant receipts regenerated independently of any derivative law',len(s),flush=True)
if __name__=='__main__':main()
