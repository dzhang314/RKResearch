module
public import ERK12AffineCardinalUnit
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial Matrix
open scoped Matrix BigOperators
noncomputable section

section Ring
variable {R : Type*} [CommRing R]

def affineEvaluateFour (v : Fin 4 → R) (x : R) : R :=
  v 0+v 1*x+v 2*x^2+v 3*x^3

theorem affine_eval_base (t x : R) :
    affineEvaluateFour (affineBase t) x=
      reducedCardinalPair t x-10*affineOrderedQuotient t x := by
  change 20*cardinalQ0 t+10*cardinalQ1 t*x+5*cardinalQ2 t*x^2+2*cardinalQ3 t*x^3=_
  simp only [reducedCardinalPair,affineOrderedQuotient]
  ring

theorem affine_eval_times_clock (t x : R) (v : Fin 4 → R) :
    affineEvaluateFour (affineTimesClock t v) x=
      x*affineEvaluateFour v x-v 3*affineOrderedQuotient t x := by
  change (0-v 3*cardinalQ0 t)+(v 0-v 3*cardinalQ1 t)*x+
    (v 1-v 3*cardinalQ2 t)*x^2+(v 2-v 3*cardinalQ3 t)*x^3=_
  simp only [affineEvaluateFour,affineOrderedQuotient]
  ring

theorem affine_eval_divided_difference (s t x : R) :
    (s-t)*affineEvaluateFour (affineDifference s t) x=
      reducedCardinalPair s x-reducedCardinalPair t x := by
  change (s-t)*(30*affineDelta0 s t+20*affineDelta1 s t*x+15*affineDelta2 s t*x^2+
    12*x^3)=_
  simp only [reducedCardinalPair,affineDelta0,affineDelta1,affineDelta2,
    cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3]
  ring

theorem affine_eval_matrix (s t x : R) (z : Fin 4 → R) :
    affineEvaluateFour (affineCardinalMatrix s t *ᵥ z) x=
      z 0*affineEvaluateFour (affineBase t) x+
      z 1*affineEvaluateFour (affineTimesClock t (affineBase t)) x+
      z 2*affineEvaluateFour (affineDifference s t) x+
      z 3*affineEvaluateFour (affineTimesClock t (affineDifference s t)) x := by
  let c := affineBase t
  let d := affineTimesClock t c
  let e := affineDifference s t
  let f := affineTimesClock t e
  simp only [affineEvaluateFour,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  change
    (c 0*z 0+d 0*z 1+e 0*z 2+f 0*z 3)+
      (c 1*z 0+d 1*z 1+e 1*z 2+f 1*z 3)*x+
      (c 2*z 0+d 2*z 1+e 2*z 2+f 2*z 3)*x^2+
      (c 3*z 0+d 3*z 1+e 3*z 2+f 3*z 3)*x^3=_
  ring

end Ring

section Field
variable {K : Type*} [Field K]

private def affineFourPoly (v : Fin 4 → K) : K[X] :=
  monomial 0 (v 0)+monomial 1 (v 1)+monomial 2 (v 2)+monomial 3 (v 3)

theorem affine_four_distinct_reads_detect (S : Finset K) (four : 4≤S.card) (v : Fin 4 → K)
    (zero : ∀ x∈S,affineEvaluateFour v x=0) : v=0 := by
  have deg : (affineFourPoly v).natDegree ≤ 3 := by
    unfold affineFourPoly
    repeat' apply natDegree_add_le_of_degree_le
    all_goals
      apply (natDegree_monomial_le _).trans
      decide
  have exactZero : affineFourPoly v=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · have nlt : (affineFourPoly v).natDegree < S.card := by omega
      have b : ((affineFourPoly v).natDegree : WithBot ℕ) < (S.card : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr nlt
      exact degree_le_natDegree.trans_lt b
    · intro x hx
      simpa [affineFourPoly,affineEvaluateFour] using zero x hx
  ext j
  have e := congrArg (fun p : K[X]=>p.coeff j.val) exactZero
  fin_cases j <;> simpa [affineFourPoly,coeff_monomial] using e

variable [CharZero K]

/-- The exact 20-dimension quotient unit forbids any nonzero
affine pair with the specified four literal scaled-root reads.
No chronological or physical hypotheses enter this lemma. -/
theorem affine_cardinal_pair_four_read_zero
    {s t : K} (ne : s≠t) (hs : monicScaledClockD s=0) (ht : monicScaledClockD t=0)
    (S : Finset K) (four : 4≤S.card) (roots : ∀ x∈S,monicScaledClockD x=0 ∧ x≠t)
    (p0 p1 q0 q1 : K)
    (read : ∀ x∈S,(p0+p1*x)*reducedCardinalPair t x=(q0+q1*x)*reducedCardinalPair s x) :
    p0=0 ∧ p1=0 ∧ q0=0 ∧ q1=0 := by
  let M := affineCardinalMatrix s t
  let v : Fin 4 → K := ![p0-q0,p1-q1,-((s-t)*q0),-((s-t)*q1)]
  have clean : ∀ x∈S,affineEvaluateFour (M *ᵥ v) x=0 := by
    intro x hx
    obtain ⟨hr,hne⟩ := roots x hx
    have hxQ : affineOrderedQuotient t x=0 := by
      have factor := affine_ordered_quotient_factor x t
      rw [hr,ht,sub_self] at factor
      exact (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hne)
    have hb : affineEvaluateFour (affineBase t) x=reducedCardinalPair t x := by
      rw [affine_eval_base,hxQ,mul_zero,sub_zero]
    have hd := affine_eval_divided_difference s t x
    have v0 : v 0=p0-q0 := rfl
    have v1 : v 1=p1-q1 := rfl
    have v2 : v 2=-((s-t)*q0) := rfl
    have v3 : v 3=-((s-t)*q1) := rfl
    change affineEvaluateFour (affineCardinalMatrix s t *ᵥ v) x=0
    rw [affine_eval_matrix,affine_eval_times_clock,affine_eval_times_clock,hxQ,
      mul_zero,mul_zero,sub_zero,sub_zero,hb,v0,v1,v2,v3]
    linear_combination read x hx-(q0+q1*x)*hd
  have ker := affine_four_distinct_reads_detect S four (M *ᵥ v) clean
  have un : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (affine_cardinal_det_nonzero ne hs ht))
  have zv : v=0 := Matrix.mulVec_injective_of_isUnit un (by simpa using ker)
  have a := congrFun zv (0:Fin 4)
  have b := congrFun zv (1:Fin 4)
  have c := congrFun zv (2:Fin 4)
  have d := congrFun zv (3:Fin 4)
  change p0-q0=0 at a
  change p1-q1=0 at b
  change -((s-t)*q0)=0 at c
  change -((s-t)*q1)=0 at d
  have q0z := (mul_eq_zero.mp (neg_eq_zero.mp c)).resolve_left (sub_ne_zero.mpr ne)
  have q1z := (mul_eq_zero.mp (neg_eq_zero.mp d)).resolve_left (sub_ne_zero.mpr ne)
  exact ⟨(sub_eq_zero.mp a).trans q0z,(sub_eq_zero.mp b).trans q1z,q0z,q1z⟩

#print axioms affine_cardinal_pair_four_read_zero

end Field
end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
