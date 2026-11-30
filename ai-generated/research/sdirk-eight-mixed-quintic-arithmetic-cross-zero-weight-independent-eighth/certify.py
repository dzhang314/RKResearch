from run0 import *
from pathlib import Path
import os
def lean():
 name='SDIRK8GenuineMixedQuinticArithmeticCrossZero';s='''module

public import Init

/-! Complete true-moment finite-place receipts on the arithmetic cross-zero branch, without terminal differentiation. -/
public section
namespace RKCert.Portable.SDIRK8GenuineMixedQuinticArithmeticCrossZero
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (1<f.length ∧ f.length≤73 ∧ h.length<f.length ∧ u.length<f.length ∧ v.length<f.length ∧ a.length≤146) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (146*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1+p*pack a
'''
 assert len(TR)==12
 for (p,n,k),ls in sorted(TR.items()):
  for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
  s+='theorem '+n+'Empty : gate '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
 return name,s+'end RKCert.Portable.'+name+'\nend\n'
def all0(ctrl=None):
 run(1031,316,ctrl);run(1129,238,ctrl);name,s=lean();f=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
 if os.environ.get('RK8_EMIT')=='1' and ctrl is None:f.write_text(s)
 else:assert f.read_text()==s
 print('no actual arithmetic J=0 fifth in this chart; ordinary endpoint weights never taken equal',flush=True)
if __name__=='__main__':all0()
