"""Original whole-height parents, complete towers, and coefficientwise obligations for both heads."""
from fibers import *
from flint import fmpq_poly
import os
for z in (fmpq_poly([-1,0,2]),fmpq_poly([2,-1,-4,1])):assert z.factor()[1]==[(z,1)]
for p,v,u in ((1031,279,316),(1783,79,191)):
 for vv in (v,-v):star(p,vv,u);arithmetic(p,vv,u)
name='SDIRK8MixedQuinticTwoOrdinaryHolesWeightIndependentEighth';here=Path(__file__).resolve().parent
s='''module

public import Init

/-! Whole residue supports of the genuine 6/7 double-hole physical quintic, without equal endpoint masses. -/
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
assert len(TR)==12
for (p,n,k),ls in sorted(TR.items()):
 d=len(ls[0])-1;assert d==next(z for q,z in [('cubic',3),('star',70),('arithmetic',102)] if n.startswith(q))
 for i,z in zip('fhuva',ls):s+='def '+n+i+' : List Nat := ['+', '.join(map(str,z))+']\n'
 s+='theorem '+n+'TrueDoubleHole : gate '+str(d)+' '+str(p)+' '+' '.join(n+i for i in 'fhuva')+' = true := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n';f=here.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':f.write_text(s)
else:assert f.read_text()==s
print('twelve complete source-derived separable residue supports; no original degree factor inferred from modular multiplicity',flush=True)
