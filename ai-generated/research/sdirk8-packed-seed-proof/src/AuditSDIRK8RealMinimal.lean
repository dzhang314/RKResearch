module

public import AuditSDIRK8AffineOrderEight
public import AuditSDIRK8SelectorReal
public import RKCert.ReviewedNative.NonsingularACWordStageFloor
import Mathlib.Tactic.NormNum

public section

/-! The real bracket, the reflected proof and the nonsingular stage floors
give a positive common diagonal and the real minimum for affine order eight. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (z eval_rat_singleton)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (QP qEval)
open Graded (HasACWordOrder)
open scoped Matrix

theorem eval_selected_has_exactACWordOrder_eight
    {K : Type*} [Field K] [CharZero K] {y : K} (root : eval P y = 0) :
    let A := (qEval z y)⁻¹ • B y
    A.IsLowerTriangular ∧ (∀ i, A i i = (qEval z y)⁻¹) ∧
      (qEval z y)⁻¹ ≠ 0 ∧ HasACWordOrder 8 A (b y) ∧ ¬ HasACWordOrder 9 A (b y) := by
  let A := (qEval z y)⁻¹ • B y
  have lo : A.IsLowerTriangular := by
    intro i j hij
    change (qEval z y)⁻¹ * B y i j = 0
    rw [B_lower y hij, mul_zero]
  have di (i : Fin 10) : A i i = (qEval z y)⁻¹ := by
    change (qEval z y)⁻¹ * B y i i = _
    rw [B_diagonal y i, mul_one]
  have dn := inv_ne_zero (eval_selected_z_ne_zero root)
  refine ⟨lo, di, dn, eval_selected_hasACWordOrder_eight_native root, fun h => ?_⟩
  have contra : 13 ≤ 10 := h.nonsingular_order_nine_stages lo
    (fun i => isUnit_iff_ne_zero.mpr ((di i).trans_ne dn))
  exact (by decide : ¬ (13 : ℕ) ≤ 10) contra

/-- The strict real affine-order-eight minimum is ten. The witness has
positive common diagonal and fails the affine order-nine condition. -/
theorem real_strictSDIRK_acWord_eight_minimal :
    (∃ (A : Matrix (Fin 10) (Fin 10) ℝ) (b : Fin 10 → ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i, A i i = γ) ∧ 0 < γ ∧
      HasACWordOrder 8 A b ∧ ¬ HasACWordOrder 9 A b) ∧
    (∀ {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {γ : ℝ},
      A.IsLowerTriangular → (∀ i, A i i = γ) → γ ≠ 0 → HasACWordOrder 8 A b → 10 ≤ s) := by
  constructor
  · obtain ⟨y, hy, root⟩ := exists_real_selector_root
    obtain ⟨lo, di, _, eight, notNine⟩ := eval_selected_has_exactACWordOrder_eight root
    have zp : 0 < qEval z y := by
      change (0 : ℝ) < ((0 : ℚ) : ℝ) + y * qEval ([1/13] : QP) y
      rw [Rat.cast_zero, zero_add, eval_rat_singleton]
      exact mul_pos ((by norm_num : (0 : ℝ) < 400205/1000).trans hy.1) (by norm_num)
    exact ⟨_, b y, _, lo, di, inv_pos.mpr zp, eight, notNine⟩
  · intro s A b γ lo di neu h
    exact h.nonsingular_order_eight_stages lo
      (fun i => isUnit_iff_ne_zero.mpr ((di i).trans_ne neu))

#print axioms eval_selected_has_exactACWordOrder_eight
#print axioms real_strictSDIRK_acWord_eight_minimal

end RKResearch.Certified.SDIRK8ACWordWitness
