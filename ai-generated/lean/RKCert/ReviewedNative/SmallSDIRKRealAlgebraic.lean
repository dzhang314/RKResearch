module

public import RKCert.ReviewedNative.SmallSDIRK
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

import RKCert.ReviewedNative.PolynomialBracket
import Mathlib.Tactic.Linarith

public section

/-!
# Real algebraic instances of the classical small SDIRKs

Exact rational brackets identify the positive quadratic root and the root
of the cubic larger than one. The root proof uses real completeness and a
factor bound on the bracket, so no floating approximation or order
condition is assumed. The witnesses then live in Mathlib's actual
relative algebraic closure of the rationals in the reals.
-/

namespace RKResearch.Certified

open RKCert.ReviewedNative.PolynomialBracket (exists_real_horner_root horner)

namespace NorsettCrouzeix23

/-- The rational bracket isolates the larger root corresponding to the
published two-stage method. -/
theorem real_root : ∃! x : ℝ, x ∈ Set.Ioo (1/2) (2/3) ∧ x^2 - 1/3 = 0 := by
  obtain ⟨x, hx, hroot⟩ := exists_real_horner_root
    (lo := 1/2) (hi := 2/3) (B := 1) (by norm_num) (by norm_num) (by norm_num)
    [-1/3, 0, 1] (by norm_num [horner]) (by norm_num [horner])
  have hx0 : x^2 - 1/3 = 0 := calc
    _ = horner [-1/3, 0, 1] x := by simp only [horner]; ring
    _ = 0 := hroot
  refine ⟨x, ⟨hx, hx0⟩, ?_⟩
  intro y hy
  have hprod : (y-x)*(y+x) = 0 := by
    linear_combination hy.2 - hx0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (by linarith only [hy.1.1, hx.1]))

end NorsettCrouzeix23

namespace Crouzeix34

/-- The rational bracket isolates the cubic root larger than one that
corresponds to the published three-stage method. -/
theorem real_root : ∃! x : ℝ, x ∈ Set.Ioo 1 (6/5) ∧ x^3-x-1/3 = 0 := by
  obtain ⟨x, hx, hroot⟩ := exists_real_horner_root
    (lo := 1) (hi := 6/5) (B := 2) (by norm_num) (by norm_num) (by norm_num)
    [-1/3, -1, 0, 1] (by norm_num [horner]) (by norm_num [horner])
  have hx0 : x^3 - x - 1/3 = 0 := calc
    _ = horner [-1/3, -1, 0, 1] x := by simp only [horner]; ring
    _ = 0 := hroot
  refine ⟨x, ⟨hx, hx0⟩, ?_⟩
  intro y hy
  have hprod : (y-x)*(y^2+y*x+x^2-1) = 0 := by
    linear_combination hy.2 - hx0
  have hpos : 0 < y^2+y*x+x^2-1 := by
    nlinarith only [hy.1.1, hx.1, sq_nonneg (y-1), sq_nonneg (x-1),
      mul_nonneg (show 0 ≤ y by linarith only [hy.1.1]) (show 0 ≤ x by linarith only [hx.1])]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')

end Crouzeix34

open Polynomial

local notation "ℝₐ" => (algebraicClosure ℚ ℝ : Type)

theorem NorsettCrouzeix23.algebraic_root :
    ∃ x : ℝₐ, (x : ℝ) ∈ Set.Ioo (1/2) (2/3) ∧ x^2-1/3 = 0 := by
  obtain ⟨x, ⟨hI, hx⟩, -⟩ := real_root
  have hxA : IsAlgebraic ℚ x := by
    refine ⟨X^2 - C (1/3), X_pow_sub_C_ne_zero (by decide) _, ?_⟩
    simpa [Rat.cast_div] using hx
  let xx : ℝₐ := ⟨x, mem_algebraicClosure_iff.mpr hxA⟩
  refine ⟨xx, hI, (algebraMap ℝₐ ℝ).injective ?_⟩
  simp only [map_sub, map_pow, map_div₀, map_one, map_ofNat, map_zero]
  exact hx

theorem Crouzeix34.algebraic_root :
    ∃ x : ℝₐ, (x : ℝ) ∈ Set.Ioo 1 (6/5) ∧ x^3-x-1/3 = 0 := by
  obtain ⟨x, ⟨hI, hx⟩, -⟩ := real_root
  have hxA : IsAlgebraic ℚ x := by
    refine ⟨X^3-X-C (1/3), ?_, ?_⟩
    · intro h
      have hc := congrArg (fun p : ℚ[X] => p.coeff 3) h
      norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_C] at hc
    · simpa [Rat.cast_div] using hx
  let xx : ℝₐ := ⟨x, mem_algebraicClosure_iff.mpr hxA⟩
  refine ⟨xx, hI, (algebraMap ℝₐ ℝ).injective ?_⟩
  simp only [map_sub, map_pow, map_div₀, map_one, map_ofNat, map_zero]
  exact hx

theorem exists_strictSDIRK_exact_three_realAlgebraic :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝₐ) (b : Fin 2 → ℝₐ) (γ : ℝₐ),
      A.IsLowerTriangular ∧ (∀ i, A i i = γ) ∧ γ ≠ 0 ∧ HasOrder 3 A b ∧ ¬ HasOrder 4 A b := by
  obtain ⟨x, -, hx⟩ := NorsettCrouzeix23.algebraic_root
  exact ⟨NorsettCrouzeix23.A x, NorsettCrouzeix23.b, smallSDIRKGamma x,
    NorsettCrouzeix23.lowerTriangular x, NorsettCrouzeix23.diagonal x,
    NorsettCrouzeix23.diagonal_ne_zero hx, NorsettCrouzeix23.order_three hx,
    NorsettCrouzeix23.not_order_four hx⟩

theorem exists_strictSDIRK_exact_four_realAlgebraic :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝₐ) (b : Fin 3 → ℝₐ) (γ : ℝₐ),
      A.IsLowerTriangular ∧ (∀ i, A i i = γ) ∧ γ ≠ 0 ∧ HasOrder 4 A b ∧ ¬ HasOrder 5 A b := by
  obtain ⟨x, -, hx⟩ := Crouzeix34.algebraic_root
  exact ⟨Crouzeix34.A x, Crouzeix34.b x, smallSDIRKGamma x,
    Crouzeix34.lowerTriangular x, Crouzeix34.diagonal x, Crouzeix34.diagonal_ne_zero hx,
    Crouzeix34.order_four hx, Crouzeix34.not_order_five hx⟩

end RKResearch.Certified
