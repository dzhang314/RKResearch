"""Assemble the newly certified integer gates on the actual matrix.
This generator contains no case search or calls to an algebra system."""
from pathlib import Path
import sys,ast
import rows as G
def le(z):
 def a(n):
  if isinstance(n,ast.Name):return d(n.id)
  if isinstance(n,ast.Constant):return str(n.value)
  return '('+a(n.left)+{ast.Sub:'-',ast.Add:'+',ast.Mult:'*'}[type(n.op)]+a(n.right)+')'
 return a(ast.parse(z,mode='eval').body)
def d(k):
 return {'g':'g','t':'t','v':'v','a':'a','x':'x','w':'w','h':'h','beta':'be','slope':'sl','feed':'fe','divisor':'dd'}.get(k,k)
def f(u,dst):
 nn=['One','Two'][u-1];ns=f'RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}.RegularRows'
 prefix=f'RKCert.ReviewedNative.SDIRK8Guarded{nn}Regular'
 s='module\n\npublic import RKCert.ReviewedNative.SDIRK8GuardedEarlyMatrix\n'+''.join('public import '+prefix+k[0].upper()+k[1:]+'\n'for k,_,_ in G.nodes0)
 s+='''import Mathlib.Tactic.FinCases

@[expose] public section
namespace '''+ns+'''
open IntegerPolyRootReplay ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
open DelayedRatio DelayedRatio.FourthTaps DelayedRatio.FifthTaps
open RegularMatrix
local notation "val" => IntegerPolyRootReplay.eval
'''
 s+=f'open Graded.VerticalSexticProjection.{nn}\n'
 s+='''variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}

def earlyValues:=earlyResidue tRes adjRes m20Res m30Res m31Res m32Res

theorem early_matrix (B : Context 1009 diagonal f q) (t a : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) :
    ∀i j,Presented f q (early B.physical t a i j) (val (earlyValues i j) B.residue):=by
  let g:=B.physical
  let v:=t/g
  let h:=a-g
  let be:=DelayedRatio.beta v
  let sl:=DelayedRatio.slope v
  let fe:=DelayedRatio.feed v
  let adj:=openingAdj g t
  let dd:=FourthTaps.divisor g v t h adj
  let fh:=FourthTaps.forcing g v h
  let m31:=(fourthPair g t h).1
  let m32:=(fourthPair g t h).2
  let m20:=2*t-adj
  let m30:=h-m31-m32
  have pg:=B.indeterminate
'''
 fin={'t':'(mul_comm g v).trans (div_mul_cancel₀ t ng)','h':'rfl','beta':'by simp only [be,DelayedRatio.beta,pow_two]','slope':'rfl','feed':'rfl','adj':'rfl','divisor':'rfl','fh':'by simp only [fh,forcing,be,pow_two]','m31':'by simp only [m31,fourthPair,secondMinor,zero_sub];rfl','m32':'rfl','m20':'rfl','m30':'rfl'}
 for key,ne,de,refs in G.job(G.nodes0):
  target=d(key);expr=le(ne) if de is None else '('+le(ne)+'/'+le(de)+')'
  vec='!['+','.join(map(d,refs))+']'
  args='B.nil'
  for k in reversed(refs):args=f'(B.cons p{k} {args})'
  s+=f'  have p{key} : Presented f q {target} (val {key}Res B.residue):=by\n'
  s+=f'    refine relabel ({key}Value B {vec} {args}) (Eq.trans ?_ (show {expr}={target} from {fin[key]}))\n'
  ids=key+'N,Term.value' if de is None else key+'N,'+key+'D,Term.value'
  s+=f'    simp [{ids}]\n'
 s+='''  have p0 : Presented f q (0:K) (val [] B.residue):=by
    simpa only [IntegerPolyRootReplay.eval,map_zero] using Presented.of_source f q (0:A)
  intro i
  fin_cases i
'''
 for row in [['0']*5,['t']+['0']*4,['m20','adj']+['0']*3,['m30','m31','m32','0','0']]:
  args='B.nil'
  for k in reversed(row):args='(B.cons p'+k+' '+args+')'
  s+='  · exact '+args+'\n'
 (dst/('SDIRK8Guarded'+nn+'EarlyMatrix.lean')).write_text(s+'\nend '+ns+'\n')
if __name__=='__main__':
 for u in (1,2):f(u,Path(sys.argv[1]))
