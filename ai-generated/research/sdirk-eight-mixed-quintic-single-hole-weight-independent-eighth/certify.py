"""Guarded original degree derivation and portable source-bound projection certificates."""
from finite import *
import os
name='SDIRK8MixedQuinticOneOrdinaryHoleWeightIndependentEighth';here=Path(__file__).resolve().parent
spanning()
# The existing fifth nonnull proof uses actual Q only; its conditional historical N is never constructed.
nonnull(inputs('arithmetic')[5])
s='''module

public import Init

/-! Two true transverse sections give finite single-hole clocks; no equal terminal output weights. -/
public section
namespace RKCert.Portable.'''+name+'''
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (n m p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=n+1 ∧ h.length=m+1 ∧ u.length≤m ∧ v.length≤n ∧ a.length≤n+m+1) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide ((n+m+2)*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
'''
for p,v,u in ((1031,279,316),(1783,79,191),(65521,181,34073)):
 for fr in ('starCubic','starNoncubic','arithmetic'):
  for ax,ls in scalar(fr,p,v,u):
   if p==65521:continue
   n=fr+ax.title()+('Main' if p==1031 else 'Control');d0=len(ls[0])-1;d1=len(ls[1])-1
   for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
   s+='theorem '+n+'FiniteSection : gate '+str(d0)+' '+str(d1)+' '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n';f=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
else:assert f.read_text()==s
print('twelve complete height and vertical receipts, with a third original-field reduction crosschecked by direct taps',flush=True)
