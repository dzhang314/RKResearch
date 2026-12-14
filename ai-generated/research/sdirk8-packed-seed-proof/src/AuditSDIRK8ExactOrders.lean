module

public import AuditSDIRK8OrdinaryFork
public import AuditSDIRK8RealMinimal
import RKCert.ReviewedNative.ACWordOrderFourCore
import Mathlib.Tactic.NormNum

public section

/-! The fifth-order fork fails for this very tableau. The word-order
lower bound applies to affine words, not to full fifth-order methods. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (z eval_rat_singleton)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (QP qEval)
open RKResearch
open Graded (HasACWordOrder)
open scoped Matrix

theorem eval_selected_exact_ordinary_four
    {K : Type*} [Field K] [CharZero K] {y : K} (root : eval P y = 0) :
    let A := (qEval z y)⁻¹ • B y
    HasOrder 4 A (b y) ∧ ¬ HasOrder 5 A (b y) :=
  ⟨(eval_selected_hasACWordOrder_eight_native root).hasOrder_four (by decide),
    eval_selected_not_order_five root⟩

theorem real_strictSDIRK_ten_exact_orders :
    ∃ (A : Matrix (Fin 10) (Fin 10) ℝ) (b : Fin 10 → ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i, A i i = γ) ∧ 0 < γ ∧
      HasACWordOrder 8 A b ∧ ¬ HasACWordOrder 9 A b ∧
      HasOrder 4 A b ∧ ¬ HasOrder 5 A b := by
  obtain ⟨y, hy, root⟩ := exists_real_selector_root
  obtain ⟨lo, di, _, eight, notNine⟩ := eval_selected_has_exactACWordOrder_eight root
  have zp : 0 < qEval z y := by
    change (0 : ℝ) < ((0 : ℚ) : ℝ) + y * qEval ([1/13] : QP) y
    rw [Rat.cast_zero, zero_add, eval_rat_singleton]
    exact mul_pos ((by norm_num : (0 : ℝ) < 400205/1000).trans hy.1) (by norm_num)
  exact ⟨_, b y, _, lo, di, inv_pos.mpr zp, eight, notNine, eval_selected_exact_ordinary_four root⟩

#print axioms eval_selected_exact_ordinary_four
#print axioms real_strictSDIRK_ten_exact_orders
end RKResearch.Certified.SDIRK8ACWordWitness
