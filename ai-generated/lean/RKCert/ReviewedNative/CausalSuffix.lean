module

public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.CausalSuffix

open scoped BigOperators Matrix

variable {R : Type*} [Semiring R]

/-- Each strict causal step adds one zero coordinate at the low end of
    the allowed support. Only columns at or after the cut need to be strict. -/
theorem pow_mulVec_prefix_zero {s cut : ℕ} {A : Matrix (Fin s) (Fin s) R}
    {v : Fin s → R} (strict : ∀ i j : Fin s, cut ≤ j.val → i ≤ j → A i j = 0)
    (zero : ∀ i : Fin s, i.val < cut → v i = 0) (k : ℕ) (i : Fin s)
    (hi : i.val < cut+k) :
    (A^k *ᵥ v) i = 0 := by
  induction k generalizing i with
  | zero =>
    simpa only [pow_zero, Matrix.one_mulVec] using
      zero i (by simpa only [Nat.add_zero] using hi)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val < cut+k
    · rw [ih j hj, mul_zero]
    · have hc : cut ≤ j.val := by omega
      have hij : i ≤ j := show i.val ≤ j.val from by omega
      rw [strict i j hc hij, zero_mul]

/-- The order of the input column is not a matrix hypothesis. Clients
    discharge a nonzero output using the exact paid ordinary or word moment. -/
theorem stage_floor_of_live_read {s cut k : ℕ} {A : Matrix (Fin s) (Fin s) R}
    {b v : Fin s → R} (strict : ∀ i j : Fin s, cut ≤ j.val → i ≤ j → A i j = 0)
    (zero : ∀ i : Fin s, i.val < cut → v i = 0)
    (live : b ⬝ᵥ (A^k *ᵥ v) ≠ 0) :
    cut+k+1 ≤ s := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_ge
  intro hs
  have hz : A^k *ᵥ v = 0 := funext fun i =>
    pow_mulVec_prefix_zero strict zero k i (i.isLt.trans_le hs)
  exact live (by rw [hz, dotProduct_zero])

/-- The literal trailing square block in physical chronology. -/
abbrev suffixMatrix {m n : ℕ} (A : Matrix (Fin (m+n)) (Fin (m+n)) R) :
    Matrix (Fin n) (Fin n) R :=
  A.submatrix (Fin.natAdd m) (Fin.natAdd m)

/-- At the level of the action, no strictness of the tail is needed.
    Zero upper-right block and zero input prefix suffice. -/
theorem pow_mulVec_split_of_prefix_zero {m n : ℕ}
    (A : Matrix (Fin (m+n)) (Fin (m+n)) R) (v : Fin (m+n) → R)
    (cross : ∀ (i : Fin m) (j : Fin n), A (Fin.castAdd n i) (Fin.natAdd m j) = 0)
    (zero : ∀ i : Fin m, v (Fin.castAdd n i) = 0) (k : ℕ) :
    (∀ i : Fin m, (A^k *ᵥ v) (Fin.castAdd n i) = 0) ∧
      ∀ i : Fin n, (A^k *ᵥ v) (Fin.natAdd m i) =
        ((suffixMatrix A)^k *ᵥ (v ∘ Fin.natAdd m)) i := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero, Matrix.one_mulVec] using zero
    · intro i
      simp only [pow_zero, Matrix.one_mulVec, Function.comp_apply]
  | succ k ih =>
    obtain ⟨hp, hs⟩ := ih
    have hA : A^(k+1) *ᵥ v = A *ᵥ (A^k *ᵥ v) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    have hD : (suffixMatrix A)^(k+1) *ᵥ (v ∘ Fin.natAdd m) =
        (suffixMatrix A) *ᵥ ((suffixMatrix A)^k *ᵥ (v ∘ Fin.natAdd m)) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    constructor
    · intro i
      rw [hA, Matrix.mulVec_apply_eq_sum A _ (Fin.castAdd n i), Fin.sum_univ_add]
      simp only [hp, cross, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · intro i
      rw [hA, hD, Matrix.mulVec_apply_eq_sum A _ (Fin.natAdd m i), Fin.sum_univ_add,
        Matrix.mulVec_apply_eq_sum (suffixMatrix A) _ i]
      simp only [hp, hs, mul_zero, Finset.sum_const_zero, zero_add,
        suffixMatrix, Matrix.submatrix_apply]

/-- Arbitrary prefix weights are allowed; only the actual suffix is read. -/
theorem dotProduct_pow_mulVec_suffix {m n : ℕ}
    (A : Matrix (Fin (m+n)) (Fin (m+n)) R) (b v : Fin (m+n) → R)
    (cross : ∀ (i : Fin m) (j : Fin n), A (Fin.castAdd n i) (Fin.natAdd m j) = 0)
    (zero : ∀ i : Fin m, v (Fin.castAdd n i) = 0) (k : ℕ) :
    b ⬝ᵥ (A^k *ᵥ v) =
      (b ∘ Fin.natAdd m) ⬝ᵥ ((suffixMatrix A)^k *ᵥ (v ∘ Fin.natAdd m)) := by
  obtain ⟨hp, hs⟩ := pow_mulVec_split_of_prefix_zero A v cross zero k
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [hp, hs, mul_zero, Finset.sum_const_zero, zero_add, Function.comp_apply]

end RKResearch.Certified.CausalSuffix
