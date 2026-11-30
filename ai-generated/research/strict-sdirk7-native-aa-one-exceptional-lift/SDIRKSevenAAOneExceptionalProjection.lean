module
public import SDIRKSevenAAOneExceptionalData
public import SDIRKSevenAAOneExceptionalGeometry
public import SDIRKSevenAAQuarticProjectionSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped BigOperators Matrix

noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

section PolynomialRead
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

def exceptionReadV (v : R) (p : List Int) : R :=
  coeffEval (fun n : Int=>(n:R)) v p

theorem exceptionReadV_map {T : Type*} [CommRing T] (f : R→+*T) (v : R) (p : List Int) :
    f (exceptionReadV v p)=exceptionReadV (f v) p := by
  induction p with
  | nil => simp [exceptionReadV,coeffEval]
  | cons a p h =>
    change f ((a:R)+v*exceptionReadV v p)=(a:T)+f v*exceptionReadV (f v) p
    rw [map_add,map_mul,map_intCast,h]

def exceptionZReadCols (v : R) (t : BivCoeff) (i : Fin 5) : R :=
  exceptionReadV v (excCol t i.val)

theorem paddedEval_any {A : Type*} (n : Nat) (x : R) (f : A→R) (d : A) (h0 : f d=0)
    (xs : List A) (hs : xs.length≤n) :
    (∑ i : Fin n,f ((xs[i.val]?).getD d)*x^i.val)=coeffEval f x xs := by
  induction n generalizing xs with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,coeffEval]
  | succ n ih =>
    cases xs with
    | nil => simp [coeffEval,h0]
    | cons a xs =>
      rw [Fin.sum_univ_succ]
      change f a*x^0+(∑ i : Fin n,f ((xs[i.val]?).getD d)*x^(i.val+1))=
        f a+x*coeffEval f x xs
      simp only [pow_zero,mul_one,pow_succ,←mul_assoc,←Finset.sum_mul]
      rw [ih xs (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hs)]
      ring

theorem exceptionZCols_read (v z : R) (t : BivCoeff) (len : t.length≤5) :
    evalCoeffs (exceptionZReadCols v t) z=coeffBiv v z t := by
  rw [coeffBivMap_apply]
  exact paddedEval_any 5 z _ [] rfl t len

theorem exception_read_pow (v : R) (p : List Int) (n : ℕ) :
    exceptionReadV v (@powR (List Int) (@listArith Int coeffIntArith) p n)=exceptionReadV v p^n := by
  letI : Arithmetic Int := coeffIntArith
  letI : Arithmetic (List Int) := listArith Int
  let g := coeffListMap (coeffIntMap R) v
  change g.f (p⇈n)=g.f p^n
  rw [g.power,native_pow]

end PolynomialRead

variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic (List Int) := listArith Int
local instance : Arithmetic BivCoeff := bivArith

set_option maxHeartbeats 4500000 in
theorem exception_Q_read (two : Bool) (z v : K) :
    5040^2*causalQ z (arithmeticCoeffs (excGap two : K)) (arithmeticCoeffs v)=
      ((exceptionExact two).qScale:K)*z^(exceptionExact two).zPower*
        coeffBiv v z (exceptionExact two).q := by
  cases two <;>
    norm_num [excGap,exceptionExact,exceptionExact1,exceptionExact2,causalQ,causalAdvance,
      arithmeticCoeffs,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial,
      coeffBivMap_apply,coeffEval] <;> ring

theorem exception_dMask_read (two : Bool) (v : K) :
    exceptionReadV v (exceptionExact two).dMask =
      v^3*arithmeticKappa v*arithmeticD v*(v-2)^(if two then 2 else 0) := by
  cases two <;>
    norm_num [exceptionExact,exceptionExact1,exceptionExact2,exceptionReadV,coeffEval,
      arithmeticKappa,arithmeticD] <;> ring

theorem exception_detMask_nonzero (two : Bool) (v : K)
    (v0 : v≠0) (v1 : v≠1) (v2 : v≠2) :
    exceptionReadV v (exceptionExact two).detMask≠0 := by
  have m : exceptionReadV v (exceptionExact two).detMask =
      (if two then (v-1)^2*(v-2) else v^2*(v-1)^4*(v-2)^5) := by
    cases two <;>
      norm_num [exceptionExact,exceptionExact1,exceptionExact2,exceptionReadV,coeffEval] <;> ring
  rw [m]
  cases two <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 v0) (pow_ne_zero 4 (sub_ne_zero.mpr v1)))
      (pow_ne_zero 5 (sub_ne_zero.mpr v2))
  · exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr v1)) (sub_ne_zero.mpr v2)

theorem exception_quartic_lead_read (two : Bool) (v : K) :
    exceptionReadV v (excCol (exceptionExact two).q 4)=(v-2)*(v-1)^2 := by
  cases two <;>
    norm_num [exceptionExact,exceptionExact1,exceptionExact2,exceptionReadV,coeffEval,excCol] <;> ring

theorem exceptionRaw_identity (two : Bool) (z v : K)
    (h : excBivZero (exceptionRawDiff (exceptionExact two))=true) :
    aaRawProjection z (excGap two : K) v=
      ((exceptionExact two).dScale:K)*exceptionReadV v (exceptionExact two).dMask*
        coeffBiv v z (exceptionExact two).d := by
  let t := exceptionExact two
  let g := coeffBivMap v z
  have e := coeffBivMap_zero v z (exceptionRawDiff t) h
  change g.f (exceptionTapeRawProj [[],[1]] (numR t.tag) [[0,1]] ⊖ numR t.dScale*[t.dMask]*t.d)=0 at e
  rw [g.sub,exceptionTapeRawProj_read,g.mul,g.mul,g.num,g.num] at e
  have vr : g.f [[0,1]]=v := by
    change coeffBiv v z [[0,1]]=_
    simp [coeffBivMap_apply,coeffEval]
  have zr : g.f [[],[1]]=z := by
    change coeffBiv v z [[],[1]]=_
    simp [coeffBivMap_apply,coeffEval]
  have tag : (numR t.tag:K)=excGap two := by
    cases two <;> norm_num [t,exceptionExact,exceptionExact1,exceptionExact2,excGap,numR]
  have d0 : (numR t.dScale:K)=(t.dScale:K) := by
    show ((Int.ofNat t.dScale:Int):K)=(t.dScale:K)
    simp
  have dm : g.f [t.dMask]=exceptionReadV v t.dMask := by
    change coeffBiv v z [t.dMask]=_
    simp [coeffBivMap_apply,coeffEval,exceptionReadV]
  rw [vr,zr,tag,d0,dm] at e
  have target : g.f t.d=coeffBiv v z (exceptionExact two).d := rfl
  rw [target] at e
  exact sub_eq_zero.mp (by simpa only [subR,sub_eq_add_neg] using e)

theorem exceptionPrem_identity (t : ExcExact) (z v : K)
    (h : excBivZero (exceptionPremDiff t)=true) :
    coeffBiv v z (excPseudoReduce t.q t.d t.steps)=coeffBiv v z t.r := by
  let g := coeffBivMap v z
  have s := coeffBivMap_zero v z (exceptionPremDiff t) h
  change g.f (excPseudoReduce t.q t.d t.steps ⊖ t.r)=0 at s
  rw [g.sub] at s
  exact sub_eq_zero.mp (by simpa only [subR,sub_eq_add_neg] using s)

theorem exceptionDet_identity (two : Bool) (v : K)
    (h : (exceptionDetDiff (exceptionExact two)).all (·==0)=true) :
    quarticDet (exceptionZReadCols v (exceptionExact two).q)
      (exceptionZReadCols v (exceptionExact two).r)=
    ((exceptionExact two).detScale:K)*
      (exceptionReadV v (excCol (exceptionExact two).q 4))^(exceptionExact two).leadPower*
      exceptionReadV v (exceptionExact two).detMask*exceptionReadV v (exceptionExact two).f := by
  let t := exceptionExact two
  let g := coeffListMap (coeffIntMap K) v
  have e := coeffEval_of_zero (fun n : Int=>(n:K)) v (exceptionDetDiff t) (·==0) h
    (fun n hn=>by rw [beq_iff_eq.mp hn,Int.cast_zero])
  let lhs := quarticDet (fun i : Fin 5=>excCol t.q i.val) (fun i : Fin 5=>excCol t.r i.val)
  let cp := @coeffProduct Int coeffIntArith
  let rhs := cp (cp (cp [Int.ofNat t.detScale] ((excCol t.q 4)⇈t.leadPower)) t.detMask) t.f
  change g.f (addCoeffs lhs (rhs.map (fun n : Int=>-n)))=0 at e
  have el : g.f lhs=quarticDet (exceptionZReadCols v t.q) (exceptionZReadCols v t.r) :=
    quarticDet_map g _ _
  have er : g.f rhs=
      (t.detScale:K)*(exceptionReadV v (excCol t.q 4))^t.leadPower*
        exceptionReadV v t.detMask*exceptionReadV v t.f := by
    change exceptionReadV v (cp (cp (cp [Int.ofNat t.detScale]
      ((excCol t.q 4)⇈t.leadPower)) t.detMask) t.f)=_
    have readProduct (p q : List Int) : exceptionReadV v (cp p q)=
        exceptionReadV v p*exceptionReadV v q :=
      @ev_product Int K coeffIntArith _ (coeffIntMap K) v p q
    rw [readProduct,readProduct,readProduct]
    change coeffEval (fun z : Int=>(z:K)) v [Int.ofNat t.detScale]*
      exceptionReadV v ((excCol t.q 4)⇈t.leadPower)*exceptionReadV v t.detMask*exceptionReadV v t.f=_
    rw [exception_read_pow]
    simp [coeffEval]
  have readSum (p q : List Int) : g.f (@addCoeffs Int coeffIntArith p q)=g.f p+g.f q :=
    @ev_add Int K coeffIntArith _ (coeffIntMap K) v p q
  have readNeg (q : List Int) : g.f (q.map (fun n : Int=>-n))= -g.f q :=
    @ev_neg Int K coeffIntArith _ (coeffIntMap K) v q
  rw [readSum,readNeg] at e
  rw [el,er] at e
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using e)

structure AAOneExceptionSpectral (two rear : Bool) (z v : K) : Prop where
  f : exceptionReadV v (exceptionExact two).f=0
  q : coeffBiv v z (exceptionExact two).q=0
  d : coeffBiv v z (exceptionExact two).d=0
  rank : exceptionRank z (excU two rear v) (excV two rear v)=0

/-- The exact input is only whole integer projection coefficients.
The three needed real equations use the original orientation and
only already-paid nonzero factors. -/
theorem oneException_spectral_of_point {two rear : Bool} {z v : K}
    (paid : exceptionProjectionPassed (exceptionExact two)=true)
    (p : AAOneExceptionPoint two rear z v) : AAOneExceptionSpectral two rear z v := by
  let t := exceptionExact two
  simp only [exceptionProjectionPassed,Bool.and_eq_true] at paid
  have q := exception_Q_read two z v
  rw [p.q,mul_zero] at q
  have sQ : (t.qScale:K)≠0 := by cases two <;> norm_num [t,exceptionExact,exceptionExact1,exceptionExact2]
  have q0 := (mul_eq_zero.mp q.symm).resolve_left (mul_ne_zero sQ (pow_ne_zero _ p.z0))
  have d := exceptionRaw_identity two z v paid.1.1
  rw [p.d] at d
  have sD : (t.dScale:K)≠0 := by cases two <;> norm_num [t,exceptionExact,exceptionExact1,exceptionExact2]
  have md : exceptionReadV v t.dMask≠0 := by
    change exceptionReadV v (exceptionExact two).dMask≠0
    rw [exception_dMask_read]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 p.v0) p.kappa) p.normalizer)
      (pow_ne_zero _ (sub_ne_zero.mpr p.v2))
  have d0 := (mul_eq_zero.mp d.symm).resolve_left (mul_ne_zero sD md)
  have r0 : coeffBiv v z t.r=0 := by
    exact (exceptionPrem_identity t z v paid.1.2).symm.trans
      (excPseudoReduce_preserves v z t.q t.d t.steps q0 d0)
  have lq : t.q.length≤5 := by cases two <;> decide
  have lr : t.r.length≤5 := by cases two <;> decide
  have det0 := quarticDet_zero_of_root (exceptionZReadCols v t.q) (exceptionZReadCols v t.r) z
    ((exceptionZCols_read v z t.q lq).trans q0) ((exceptionZCols_read v z t.r lr).trans r0)
  have e := exceptionDet_identity two v paid.2
  change quarticDet (exceptionZReadCols v t.q) (exceptionZReadCols v t.r)=_ at e
  rw [det0] at e
  have sE : (t.detScale:K)≠0 := by cases two <;> norm_num [t,exceptionExact,exceptionExact1,exceptionExact2]
  have l : exceptionReadV v (excCol t.q 4)≠0 := by
    change exceptionReadV v (excCol (exceptionExact two).q 4)≠0
    rw [exception_quartic_lead_read]
    exact mul_ne_zero (sub_ne_zero.mpr p.v2) (pow_ne_zero 2 (sub_ne_zero.mpr p.v1))
  exact ⟨(mul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero (mul_ne_zero sE (pow_ne_zero _ l))
      (exception_detMask_nonzero two v p.v0 p.v1 p.v2)),q0,d0,p.rank⟩

#print axioms oneException_spectral_of_point
end
end RKResearch.Certified.MixedResidue.AAFour
end
