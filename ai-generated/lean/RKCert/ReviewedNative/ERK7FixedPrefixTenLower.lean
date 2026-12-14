module

public import RKCert.ReviewedNative.ERK7FixedPrefixTen
import RKCert.ReviewedNative.CausalSuffix
import RKCert.ReviewedNative.GradedPrefix
import Mathlib.Tactic.LinearCombination

public section

/-! # Ten stages are necessary for this order-seven continuation

The column q = c − 5c² − 3A(c²) + 6c³ vanishes on the first six rows.
Four order conditions make bᵀA³q live. Strict chronology then forces
ten stages, even if the seventh stage and every output weight change. -/

namespace RKResearch.Certified.ERK7FixedPrefixTen

open FiniteRootedTree
open scoped FiniteRootedTree Matrix

variable {s : ℕ} {R : Type*} [CommRing R]

/-- Homogenize to degree three for the integer prefix receipt. -/
private def q (X : Matrix (Fin s) (Fin s) R) (e : R) : Fin s → R :=
  e^2 • Φ (bushyTree 2) X - (5*e) • Φ (bushyTree 3) X -
    (3 : R) • Φ (leaf ◂ bushyTree 3) X + (6 : R) • Φ (bushyTree 4) X

private theorem qInt : ∀ i : Fin 7, i.val < 6 →
    q ERK6FactorialSeven.AInt ERK6FactorialSeven.D i = 0 := by decide +kernel

private theorem q_zero {d : R} (hd : (ERK6FactorialSeven.D : R) * d = 1)
    (i : Fin 7) (hi : i.val < 6) : q (ERK6FactorialSeven.A d) 1 i = 0 := by
  let f := Int.castRingHom R
  have hf : f ERK6FactorialSeven.D * d = 1 := hd
  have hs : ERK6FactorialSeven.AInt.map f = f ERK6FactorialSeven.D • ERK6FactorialSeven.A d := by
    change _ = f ERK6FactorialSeven.D • (d • ERK6FactorialSeven.AInt.map f)
    rw [smul_smul, hf, one_smul]
  have scale (t : FiniteRootedTree) :
      f (Φ t ERK6FactorialSeven.AInt i) = f ERK6FactorialSeven.D ^ ((t.order : ℕ)-1) *
        Φ t (ERK6FactorialSeven.A d) i := by
    have h := congrFun (RKResearch.map_Φ f t ERK6FactorialSeven.AInt) i
    rw [hs, Φ_matrix_smul] at h
    exact h
  have h := congrArg f (qInt i hi)
  simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add,
    map_mul, map_pow, map_zero, scale] at h
  simp only [f, Int.coe_castRingHom, Int.cast_ofNat,
    show ((bushyTree 2).order : ℕ)-1 = 1 by decide,
    show ((bushyTree 3).order : ℕ)-1 = 2 by decide,
    show ((leaf ◂ bushyTree 3).order : ℕ)-1 = 3 by decide,
    show ((bushyTree 4).order : ℕ)-1 = 3 by decide] at h
  apply ((IsUnit.of_mul_eq_one d hd).pow 3).mul_left_cancel
  rw [mul_zero, ← h]
  simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def lift3 (t : FiniteRootedTree) := leaf ◂ (leaf ◂ (leaf ◂ t))

private theorem paid {X : Matrix (Fin s) (Fin s) R} {w : Fin s → R}
    (ho : HasOrder 7 X w) :
    (2520 : R) * (w ⬝ᵥ (X^3 *ᵥ q X 1)) = 1 := by
  have step (t : FiniteRootedTree) (n : ℕ) (ht : ((lift3 t).order : ℕ) ≤ 7)
      (hn : ((lift3 t).factorial : ℕ) = n) :
      (n : R) * (w ⬝ᵥ (X^3 *ᵥ Φ t X)) = 1 := by
    have hΦ : Φ (lift3 t) X = X^3 *ᵥ Φ t X := by
      simp only [lift3, Φ, one_mul, Matrix.mulVec_mulVec, pow_succ', pow_zero, mul_one]
    simpa only [hn, hΦ] using ho (lift3 t) ht
  have e₁ := step (bushyTree 2) 120 (by decide) (by decide)
  have e₂ := step (bushyTree 3) 360 (by decide) (by decide)
  have e₃ := step (leaf ◂ bushyTree 3) 2520 (by decide) (by decide)
  have e₄ := step (bushyTree 4) 840 (by decide) (by decide)
  simp only [Nat.cast_ofNat] at e₁ e₂ e₃ e₄
  simp only [q, one_pow, one_smul, mul_one, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination 21 * e₁ - 35 * e₂ - 3 * e₃ + 18 * e₄

/-- The first six rows of the literal head already force ten stages at order seven. -/
theorem stage_floor_six_prefix [Nontrivial R] {X : Matrix (Fin s) (Fin s) R} {w : Fin s → R}
    {d : R} (hd : (ERK6FactorialSeven.D : R) * d = 1) (hs : 6 ≤ s)
    (head : X.submatrix (Fin.castLE hs) (Fin.castLE hs) =
      (ERK6FactorialSeven.A d).submatrix (Fin.castLE (by decide : 6 ≤ 7))
        (Fin.castLE (by decide : 6 ≤ 7)))
    (he : ERK X) (ho : HasOrder 7 X w) : 10 ≤ s := by
  have hz (i : Fin s) (hi : i.val < 6) : q X 1 i = 0 := by
    let j : Fin 6 := ⟨i.val, hi⟩
    let j₇ := Fin.castLE (by decide : 6 ≤ 7) j
    have hp (t : FiniteRootedTree) : Φ t X i = Φ t (ERK6FactorialSeven.A d) j₇ := by
      have hx := congrFun (Graded.Φ_prefix (A := X) (fun _ _ h => he h) hs t) j
      change Φ t (X.submatrix _ _) j = Φ t X i at hx
      rw [head] at hx
      exact hx.symm.trans (congrFun (Graded.Φ_prefix
        (fun _ _ h => ERK6FactorialSeven.explicit d h) (by decide : 6 ≤ 7) t) j)
    simpa only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hp] using q_zero hd j₇ hi
  refine CausalSuffix.stage_floor_of_live_read (A := X) (cut := 6) (k := 3) (b := w)
    (fun _ _ _ h => he h) hz ?_
  intro dead
  have h := paid ho
  rw [dead, mul_zero] at h
  exact zero_ne_one h

/-- The seven-row statement is the restriction to the complete literal head. -/
theorem stage_floor [Nontrivial R] {X : Matrix (Fin s) (Fin s) R} {w : Fin s → R}
    {d : R} (hd : (ERK6FactorialSeven.D : R) * d = 1) (hs : 7 ≤ s)
    (head : X.submatrix (Fin.castLE hs) (Fin.castLE hs) = ERK6FactorialSeven.A d)
    (he : ERK X) (ho : HasOrder 7 X w) : 10 ≤ s :=
  stage_floor_six_prefix hd ((by decide : 6 ≤ 7).trans hs)
    (congrArg (fun M => Graded.prefixMatrix M (by decide : 6 ≤ 7)) head) he ho

end RKResearch.Certified.ERK7FixedPrefixTen

#print axioms RKResearch.Certified.ERK7FixedPrefixTen.stage_floor_six_prefix
#print axioms RKResearch.Certified.ERK7FixedPrefixTen.stage_floor
