module

public import RKCert.ReviewedNative.SDIRK6ACWordWitnessReplay
public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.PolynomialBracket

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The canonical word-tree bridge and the two real root brackets. -/
namespace RKResearch.Certified.SDIRK6ACWordWitness

open RKResearch FiniteRootedTree Graded CubicQuadraticQuadraticReplay
open CubicCubicQuadraticReplay (val3 v3 v2)
open RKCert.ReviewedNative.PolynomialBracket (horner exists_real_horner_root)
open scoped FiniteRootedTree Matrix

private theorem covered_wordTree {t : FiniteRootedTree} (ht : ACWordTree t) :
    ∃ w, wordTree w = t := by
  induction ht with
  | leaf => exact ⟨[], rfl⟩
  | clock _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨true :: w, rfl⟩
  | primitive _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨false :: w, rfl⟩

theorem hasACWordOrder_six {K : Type*} [Field K] [CharZero K] {z y : K}
    (h : RootPair z y) : HasACWordOrder 6 (A z y) (b z y) := by
  intro t ht hp
  obtain ⟨w, rfl⟩ := covered_wordTree ht
  rw [wordTree_order] at hp
  exact word_weight h w (by omega)

private def cubicCoeffs : List ℝ := [-48, 72, -18, 1]
private def quadraticCoeffs (z : ℝ) : List ℝ :=
  [21*z^2-280*z+216, -(33*z^2-440*z+344), 8]

private theorem cubic_read (z : ℝ) :
    horner cubicCoeffs z = z^3-18*z^2+72*z-48 := by
  norm_num [horner, cubicCoeffs]
  ring

private theorem quadratic_read (z u : ℝ) :
    horner (quadraticCoeffs z) u = 8*u^2-(33*z^2-440*z+344)*u+21*z^2-280*z+216 := by
  norm_num [horner, quadraticCoeffs]
  ring

/-- Only the two rational sign brackets are used; no coefficient-field
irreducibility or injective evaluation is needed. -/
theorem exists_real_rootPair : ∃ z y : ℝ, 0 < z ∧ RootPair z y := by
  obtain ⟨z, hz, hZ⟩ := exists_real_horner_root
    (lo:=(83:ℝ)/100) (hi:=(84:ℝ)/100) (B:=1) (by norm_num) (by norm_num) (by norm_num)
    cubicCoeffs (by rw [cubic_read]; norm_num) (by rw [cubic_read]; norm_num)
  rw [cubic_read] at hZ
  have hp : 0 < z := (by norm_num : (0:ℝ) < 83/100).trans hz.1
  have hsq : z^2 ≤ ((84:ℝ)/100)^2 := by
    have h : 0 ≤ ((84:ℝ)/100-z)*((84:ℝ)/100+z) :=
      mul_nonneg (sub_nonneg.mpr hz.2.le) (by linarith only [hp])
    nlinarith only [h]
  have hl : horner (quadraticCoeffs z) (1/2) < 0 := by
    rw [quadratic_read]
    nlinarith only [hz.1, hsq]
  have hh : 0 < horner (quadraticCoeffs z) (7/10) := by
    rw [quadratic_read]
    nlinarith only [hz.1, hsq]
  obtain ⟨u, _, hH⟩ := exists_real_horner_root
    (lo:=(1:ℝ)/2) (hi:=(7:ℝ)/10) (B:=1) (by norm_num) (by norm_num) (by norm_num)
    (quadraticCoeffs z) hl hh
  rw [quadratic_read] at hH
  refine ⟨z, 8*u, hp, ⟨?_, ?_⟩⟩
  · norm_num [val3, v3, red]
    linear_combination hZ
  · norm_num [val6, v2, val3, v3, red]
    linear_combination 8*hH

theorem exists_real_strictSDIRK_six_stage_acWord_order_six_not_order_five :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (b : Fin 6 → ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i, A i i = γ) ∧ 0 < γ ∧
      HasACWordOrder 6 A b ∧ ¬ HasOrder 5 A b := by
  obtain ⟨z, y, hz, h⟩ := exists_real_rootPair
  exact ⟨A z y, b z y, z⁻¹, lowerTriangular z y, common_diagonal h hz.ne',
    inv_pos.mpr hz, hasACWordOrder_six h, not_order_five h⟩

end RKResearch.Certified.SDIRK6ACWordWitness
