module
public import ERKThreeLivingRawSyzygyScalar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Integration by parts as a characteristic-zero polynomial identity. -/
theorem raw_prefix_polynomial_fubini (P : K[X]) :
    primitive (primitive P)+primitive (X*P)=X*primitive P := by
  have h : primitive (primitive P)=X*primitive P-primitive (X*P) := by
    induction P using Polynomial.induction_on' with
    | add F G hf hg =>
      simp only [map_add,mul_add,hf,hg]
      abel
    | monomial n a =>
      simp only [primitive_monomial,X_mul_monomial]
      rw [←monomial_sub]
      congr 1
      push_cast
      have n1 : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
      have n2 : (n:K)+1+1≠0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
      field_simp [n1,n2] <;> ring
  rw [h,sub_add_cancel]

/-- Degree-five model of the leading-term-cancelled sextic difference. -/
def rawPrefixLateMarkerModel (e x : K) : K[X] :=
  monomial 5 (e*x/5)-monomial 4 (e*x^2/10)

theorem raw_prefix_late_marker_model_scalar (e x : K) :
    let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
    rawPrefixLateMarkerModel e x = X^3*P-(6:K) • primitive (X^2*P) ∧
    rawPrefixLateMarkerModel e x =
      (-(3*x^2/5)) • (X*P)+(6*x^2/5) • primitive P+
      (7*x/5) • (X^2*P)-(24*x/5) • (X*primitive P) := by
  dsimp only
  constructor <;> ext n <;>
    simp only [rawPrefixLateMarkerModel,rawPrefixCubic,mul_add,map_add,
      primitive_monomial,X_mul_monomial,X_pow_mul_monomial,
      coeff_add,coeff_sub,smul_eq_C_mul,coeff_C_mul,
      coeff_monomial_apply] <;>
    norm_num <;>
    split_ifs <;> ring

theorem raw_prefix_late_marker_model_receipts (e x : K) :
    (rawPrefixLateMarkerModel e x).natDegree≤5 ∧
    (rawPrefixLateMarkerModel e x).eval 0=0 ∧
    (primitive (rawPrefixLateMarkerModel e x)).eval x=e*x^7/75 := by
  unfold rawPrefixLateMarkerModel
  refine ⟨natDegree_sub_le_of_le (natDegree_monomial_le _)
    ((natDegree_monomial_le _ (m:=4)).trans (by decide : 4≤5)),by simp,?_⟩
  rw [map_sub,primitive_monomial,primitive_monomial,eval_sub,eval_monomial,eval_monomial]
  norm_num
  ring

theorem raw_prefix_cubic_at_old_clock (e x : K) :
    let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
    (primitive P).eval x=e*x^4/60 ∧ (primitive (primitive P)).eval x=0 := by
  dsimp only
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  change (primitive P).eval x=e*x^4/60 ∧ (primitive (primitive P)).eval x=0
  have f := raw_prefix_cubic_primitive (e*x^2/5) (-(e*x)) e x 0
  have g := raw_prefix_cubic_primitive (e*x^2/5) (-(e*x)) e x 1
  norm_num at f g
  have j0 : (primitive P).eval x=e*x^4/60 := by
    change (primitive (rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval x=_
    rw [f]
    ring
  have j1 : (primitive (X*P)).eval x=e*x^5/60 := by
    change (primitive (X*rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval x=_
    rw [g]
    ring
  have h := congrArg (fun Q : K[X]=>Q.eval x) (raw_prefix_polynomial_fubini P)
  rw [eval_add,eval_mul,eval_X,j0,j1] at h
  refine ⟨j0,?_⟩
  linear_combination h

#print axioms raw_prefix_polynomial_fubini
#print axioms raw_prefix_late_marker_model_scalar
#print axioms raw_prefix_late_marker_model_receipts
#print axioms raw_prefix_cubic_at_old_clock

end
end RKResearch.Certified.Graded
end
