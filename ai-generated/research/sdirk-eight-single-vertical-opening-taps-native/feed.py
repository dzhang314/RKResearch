"""Regenerate native links between protected literal 10 and the physical feed cubic."""
import ast,json,os,re,sys
from pathlib import Path
from flint import fmpz_poly as Z,nmod_poly as F
from hashlib import sha256
out=Path(sys.argv[1]);r=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
L=Path(os.environ.get('RK_RATIO_LEAN',str(r.parent/'lean/RKCert/ReviewedNative')))
def l(p):return '['+','.join(str(int(a))for a in p)+']'
def pd(name,z):
 if len(z)<110:return 'def '+name+' : ZP := '+l(z)+'\n'
 ns=[];s=''
 for k in range(0,len(z),72):
  n=name+'Part'+str(k//72);ns.append(n);s+='set_option maxHeartbeats 1000000 in\ndef '+n+' : ZP := '+l(list(z)[k:k+72])+'\n'
 return s+'def '+name+' : ZP := List.flatten ['+','.join(ns)+']\n'
p=1009;fm=lambda z:F([int(x)%p for x in z],p);red=lambda z:Z([int(x)%p for x in z]);n1=lambda z:sum(abs(int(a))for a in z)
for u,nn in enumerate(('One','Two'),1):
 raw=(L/f'SDIRK8SingleRatio{nn}Relation.lean').read_text()
 get=lambda n:Z(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',raw,re.M)[1]))
 dint=Z(next(z['field']for z in json.loads((r/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())if z['kind']=='single'and z['u']==u))
 ars=(L/f'SDIRK8Projective{nn}Numerators.lean').read_text()
 target=Z(ast.literal_eval(re.search('^def projectiveNumerators : List ZP := (.*)$',ars,re.M)[1])[10])
 w=red(get('ratioSlope'));n=-red(get('ratioIntercept'));di=red(dint)
 # numerator on Outer [-2,1,4,-1], with one extra denominator relative to ordinary homogenization.
 h=Z([]);bd=0
 for j,coef in enumerate((-1,4,1,-2),1):
  a=red([coef]);h=w**j*a+n*h;bd=n1(w)**j*n1(a)+n1(n)*bd
 M=red(w);a,t=divmod(fm(target)-fm(h)*fm(M),fm(di));assert not t
 A=Z([int(i)for i in a]);J=(di*A+h*M-target)//p
 assert di*A+h*M==target+p*J
 base=2**(n1(di)*n1(A)+bd*n1(M)+n1(target)+p*n1(J)+1).bit_length()
 dm=int(dint.leading_coefficient())
 q=f'''module

public import RKCert.ReviewedNative.PolynomialHomogeneousOuter
public import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator
public import RKCert.ReviewedNative.SDIRK8SingleRatio{nn}Unit
public import RKCert.ReviewedNative.SDIRK8Projective{nn}Numerators
public import RKCert.ReviewedNative.SDIRK8WeightedOpeningTaps
import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Feed{nn}
open Graded.VerticalSexticProjection.{nn} IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate ReducedNumerator Polynomial

def feedForm : Outer := [.atom [-2],.atom [1],.atom [4],.atom [-1]]
def formalNumerator : Expr := numerator (.minus (.atom []) (.atom ratioIntercept)) (.atom ratioSlope) feedForm
def targetNumerator : ZP := projectiveNumerators[10]!

'''
 for n,z in [('matchingMultiplier',M),('matchingQuotient',A),('matchingCorrection',J)]:q+=pd(n,z)
 q+=f'''
set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem exact_residue_link : certified 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection formalNumerator {base} = true := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem target_is_unit : IsUnit (IntegerPolyRootReplay.eval targetNumerator
    (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])))) := by
  have mem : targetNumerator ∈ projectiveNumerators := by decide
  let ev : ZP → AdjoinRoot (IntegerPolyRootReplay.eval diagonal (X:(ZMod 1009)[X])) :=
    fun f => IntegerPolyRootReplay.eval f (AdjoinRoot.root (IntegerPolyRootReplay.eval diagonal X))
  have seen : ev targetNumerator ∈ projectiveNumerators.map ev := List.mem_map_of_mem (f:=ev) mem
  exact isUnit_of_dvd_unit (List.dvd_prod seen) entire_projective_product_isUnit

set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem feed_nonzero {{K : Type*}} [Field K] [CharZero K] (g v : K)
    (roots : ∀ i,Bivariate.value g v (forms i)=0) (d0 : IntegerPolyRootReplay.eval diagonal g=0) :
    DelayedRatio.feed v≠0 := by
  let _ : Fact (Nat.Prime 1009) := ⟨by decide⟩
  have n := physical_ne_zero (S:=ZMod 1009) 1009 diagonal targetNumerator matchingMultiplier matchingQuotient
    matchingCorrection diagonal.dropLast {dm} formalNumerator (by decide) (by decide)
    (by decide) (by decide) exact_residue_link target_is_unit g d0
  obtain ⟨live,ratio⟩ := ratio_at_common_root g v roots d0
  have e : Packing.read g (.atom ratioSlope)*v = Packing.read g (.minus (.atom []) (.atom ratioIntercept)) := by
    change IntegerPolyRootReplay.eval ratioSlope g*v=0-IntegerPolyRootReplay.eval ratioIntercept g
    rw [zero_sub,mul_comm];exact (eq_div_iff live).mp ratio
  have cross : Bivariate.value g v feedForm=DelayedRatio.feed v:=by
    simp [feedForm,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval,DelayedRatio.feed,DelayedRatio.beta]
    ring
  intro lost
  apply n
  unfold formalNumerator
  rw [numerator_read g v _ _ _ e,cross,lost,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Feed{nn}
'''
 name=f'SDIRK8Projective{nn}PhysicalFeed.lean';(out/name).write_text(q)
 print(nn,'p',p,'deg(D)',di.degree(),'deg(h)',h.degree(),'W*h equivalent protected[10]; exact quotient/correction; source',sha256(q.encode()).hexdigest())
