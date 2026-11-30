"""The actual non-derivative quintic pencil on the whole lost star-fifth-slope locus."""
from lost import *
import os
for p,v,u in ((1031,279,316),(1783,79,191)):
 for vv in (v,-v):
  N,rs=ctrl(p,vv,u);assemble(p,N,rs,'star'+('Plus' if vv>0 else 'Minus')+('Main' if p==1031 else 'Control'),'lostFifthShape')
name='SDIRK8MixedQuinticLostFifthSlopesWeightIndependentEighth';here=Path(__file__).resolve().parent
s='''module

public import Init

/-! Whole lost fifth-slope star field for a genuine quintic, without any shared-root assumption. -/
public section
namespace RKCert.Portable.'''+name+'''
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (n p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=n+1 ∧ h.length≤n ∧ u.length≤n ∧ v.length≤n ∧ a.length≤2*n+1) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (2*(n+1)*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
assert len(TR)==4
for (p,n,k),ls in sorted(TR.items()):
 d=len(ls[0])-1;assert d==12
 for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
 s+='theorem '+n+'TrueLostFifthSlope : gate '+str(d)+' '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n';f=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
else:assert f.read_text()==s
print('four complete degree-12 source-bound receipts on the genuine undifferentiated three-row pencil',flush=True)
