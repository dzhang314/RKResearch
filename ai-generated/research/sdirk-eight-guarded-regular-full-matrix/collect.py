"""Connect the eighteen fifth-row gates to the fifth row of the native tableau model."""
from pathlib import Path
import sys,ast
import late as L
G=L.G
def d(k):
 return {'beta':'be','slope':'sl','feed':'fe','diff':'dx','next':'nextHead','r':'rr','det':'dt'}.get(k,k)
def le(z):
 def a(n):
  if isinstance(n,ast.Name):return d(n.id)
  if isinstance(n,ast.Constant):return str(n.value)
  return '('+a(n.left)+{ast.Sub:'-',ast.Add:'+',ast.Mult:'*'}[type(n.op)]+a(n.right)+')'
 return a(ast.parse(z,mode='eval').body)
def emit(keys,normal,qual=''):
 s=''
 for key,ne,de,refs in G.job(keys):
  target=d(key);expr=le(ne) if de is None else '('+le(ne)+'/'+le(de)+')'
  vec='!['+','.join(map(d,refs))+']'
  args='B.nil'
  for k in reversed(refs):args=f'(B.cons p{k} {args})'
  # Prefix of the gate terms is independent of the prefix of the fibre values.
  termpre='Guarded.RegularRows.' if qual else 'Guarded.LateRows.'
  s+=f'  have p{key} : Presented f q {target} (val {qual}{key}Res B.residue):=by\n'
  s+=f'    refine relabel ({qual}{key}Value B {vec} {args}) (Eq.trans ?_ (show {expr}={target} from {normal.get(key,"rfl")}))\n'
  ids=termpre+key+'N,'+(termpre+key+'D,'if de else '')+'Term.value'
  s+=f'    simp [{ids}]\n'
 return s
def make(nn,dst):
 ns=f'RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fibre{nn}.LateRows'
 pre='RKCert.ReviewedNative.SDIRK8Guarded'+nn
 s='module\n\npublic import '+pre+'EarlyMatrix\n'+''.join('public import '+pre+'Late'+k[0].upper()+k[1:]+'\n' for k,_,_ in L.nodes)+'''
import Mathlib.Tactic.FinCases
@[expose] public section
namespace '''+ns+'''
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded
open DelayedRatio DelayedRatio.FourthTaps DelayedRatio.FifthTaps RegularMatrix
local notation "val" => IntegerPolyRootReplay.eval
'''
 s+=f'open Graded.VerticalSexticProjection.{nn}\nvariable {{A K Q : Type*}} [CommRing A] [Field K] [CommRing Q] {{f : A→+*K}} {{q : A→+*Q}}\n'
 s+='''def lastValues : Fin 5→ZP:=![m40Res,m41Res,m42Res,m43Res,[]]
def fullValues : Matrix (Fin 5) (Fin 5) ZP:=fun i=>Fin.lastCases lastValues RegularRows.earlyValues i

theorem full_low (k : Fin 4) (j : Fin 5) : fullValues k.castSucc j=RegularRows.earlyValues k j:=by
  fin_cases k <;> rfl

theorem full_matrix (B : Context 1009 diagonal f q) (t a x : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) (px : Presented f q x (val xResidue B.residue)) :
    ∀i j,Presented f q (Fifth.reconstructed dataNN B.physical t a x i j) (val (fullValues i j) B.residue):=by
  let g:=B.physical
  let v:=t/g
  let h:=a-g
  let be:=DelayedRatio.beta v
  let sl:=DelayedRatio.slope v
  let fe:=DelayedRatio.feed v
  let m31:=(fourthPair g t h).1
  let m32:=(fourthPair g t h).2
  let hop:=Bivariate.value g v (dataNN .hop true false false)
  let mark:=Bivariate.value g v (dataNN .hop true false true)
  let w:=Bivariate.value g v (dataNN .hop false false false)
  let y:=x-g
  let dx:=x-a
  let rr:=-(hop+a*mark)
  let cu:=cU g v y
  let cv:=cV v
  let hu:=hU v t y dx rr w
  let hv:=hV v rr
  let dt:=cu*hv-cv*hu
  let fy:=forcing g v y
  let rhsBase:=w*dx*sl
  let rhs:=w*dx*sl*(y-t)*y
  let u5:=(cramerPair g t y dx rr w).1
  let v5:=(cramerPair g t y dx rr w).2
  let head:=FifthTaps.headValue g t h (t*m31+2*t*m32)
  let nextHead:=headNext g t y u5 v5
  let m43:=nextHead/head
  let m42:=(v5-t*u5-h*(h-t)*m43)/(2*t^2)
  let m41:=(u5-2*t*m42-h*m43)/t
  let m40:=y-m41-m42-m43
  have pg:=B.indeterminate
  have phop:=h10Paired B v pv
  have pmark:=h10aPaired B v pv
  have pw:=h00Paired B v pv
  have earlyP:=RegularRows.early_matrix B t a ng pv pa
  have pt : Presented f q t (val RegularRows.tRes B.residue):=earlyP 1 0
  have pm31 : Presented f q m31 (val RegularRows.m31Res B.residue):=earlyP 3 1
  have pm32 : Presented f q m32 (val RegularRows.m32Res B.residue):=earlyP 3 2
'''.replace('dataNN','data'+nn)
 s+=emit([k for k in G.nodes0 if k[0] in ('h','beta','slope','feed')],{'beta':'by simp only [be,DelayedRatio.beta,pow_two]'},'RegularRows.')
 s+=emit(L.nodes,{'r':'by simp only [rr,zero_sub]','cv':'by simp only [cv,cV,zero_sub,be]','fy':'by simp only [fy,forcing,be,pow_two]','head':'by simp only [head,FifthTaps.headValue,sl,fe,v,pow_succ,pow_zero,one_mul]','next':'by simp only [nextHead,headNext,sl,fe,v,pow_succ,pow_zero,one_mul]','m42':'by simp only [m42,pow_two]'})
 s+='''  have p0 : Presented f q (0:K) (val [] B.residue):=by
    simpa only [IntegerPolyRootReplay.eval,map_zero] using Presented.of_source f q (0:A)
  have w₀ : modelTable dataNN g v 0 .hop false false=w:=by simp [modelTable,w]
  have last : ∀j,Presented f q ((![m40,m41,m42,m43,0] : Fin 5→K) j) (val (lastValues j) B.residue):=
    B.cons pm40 (B.cons pm41 (B.cons pm42 (B.cons pm43 (B.cons p0 B.nil))))
  intro i
  refine Fin.lastCases ?_ (fun k=>?_) i
  · change ∀j,Presented f q (Fifth.reconstructed dataNN g t a x 4 j) (val (lastValues j) B.residue)
    unfold Fifth.reconstructed
    rw [w₀]
    exact last
  · intro j
    have eq:=congrFun (congrFun (early_eq dataNN g t a x) k) j
    change Fifth.reconstructed dataNN g t a x k.castSucc j=early g t a k j at eq
    rw [eq,full_low]
    exact earlyP k j
'''.replace('dataNN','data'+nn)
 (dst/('SDIRK8Guarded'+nn+'CompleteMatrix.lean')).write_text(s+'\nend '+ns+'\n')
if __name__=='__main__':
 for n in ('One','Two'):make(n,Path(sys.argv[1]))
