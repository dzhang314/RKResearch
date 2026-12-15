module

public import RKCert.ReviewedNative.ACWordComplementaryMoments
public import RKCert.ReviewedNative.ComplementaryCut

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Complementary zero-diagonal count on the two physical model spaces -/

namespace RKResearch.Certified.Graded

open Module Reverse
open scoped BigOperators

variable {K : Type*} [Field K] {s h ℓ p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Polynomial columns in 1−c, together with the normalized forward word defects. -/
noncomputable abbrev forwardWordModel (A : Matrix (Fin s) (Fin s) K) (h : ℕ) :=
  (Fintype.linearCombination K (fun k : Fin (h+1) => reflectedClock A ^ k.val)).range ⊔
    acWordZeroSpace A h

/-- Polynomial rows in 1−c with their actual output weights, plus the reverse defects. -/
noncomputable abbrev reverseWordModel (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (ℓ : ℕ) :=
  (Fintype.linearCombination K (fun j : Fin (ℓ+1) => reflectedStageWeight A b j.val)).range ⊔
    reverseWordDefect A b ℓ

private theorem split_model {j : ℕ} {g : Fin j → Fin s → K} {D : Submodule K (Fin s → K)}
    {v : Fin s → K} (hv : v ∈ (Fintype.linearCombination K g).range ⊔ D) :
    ∃ a : Fin j → K, v - (∑ i, a i • g i) ∈ D := by
  obtain ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨a, ?_⟩
  change Fintype.linearCombination K g a + z - Fintype.linearCombination K g a ∈ D
  rwa [add_sub_cancel_left]

/-- The reflected polynomial-plus-defect model uses only genuine word columns. -/
theorem forwardWordModel_le (A : Matrix (Fin s) (Fin s) K) (h : ℕ) :
    forwardWordModel A h ≤ acWordSpace A h := by
  intro x hx
  obtain ⟨u, hu⟩ := split_model hx
  exact mem_acWordSpace_of_reflected_model hu

private theorem split_test_zero (ha : A.IsLowerTriangular)
    {i : Fin s} {x y : Fin s → K} (hx : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0) (n d : ℕ) :
    row y (diag (reflectedClock A ^ d) (mat A (diag (reflectedClock A ^ (n-d)) x))) = 0 := by
  have pivot := volterra_pivot ha i x start
  rw [LinearMap.mem_ker.mp hx, Pi.zero_apply] at pivot
  have vanish : A i i * x i = 0 := by
    by_cases hi : A i i = 0
    · rw [hi, zero_mul]
    rw [(mul_eq_zero.mp pivot.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hi)), mul_zero]
  change (∑ j, y j * ((reflectedClock A ^ d) j *
    ∑ k, A j k * ((reflectedClock A ^ (n-d)) k * x k))) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : i < j
  · rw [stop j hj, zero_mul]
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [start k hk, mul_zero, mul_zero]
  by_cases jk : j < k
  · rw [ha jk, zero_mul]
  rw [show j = i by omega, show k = i by omega, mul_left_comm, vanish, mul_zero]

/-- Equation (3) on the polynomial-plus-defect spaces. The reverse kernel
is written as the annihilator of the Volterra image, with no adjoint tableau. -/
theorem HasACWordOrder.complementary_zero_sites (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  refine volterra_complementary_cut ha inf_le_right inf_le_right ?_
  intro i x hx y hy start stop
  obtain ⟨u, hu⟩ := split_model (Submodule.mem_inf.mp hx).1
  obtain ⟨w, hw⟩ := split_model (Submodule.mem_inf.mp hy).1
  by_cases zero : w = 0
  · right
    apply mem_annih.mpr
    intro z hz
    obtain ⟨a, ha'⟩ := split_model (Submodule.mem_inf.mp hz).1
    rw [ho.reflected_pair ha' hw (by omega), zero]
    simp
  have pure := ho.reflected_primitive_separates hu hw (le_max_left h ℓ) (le_max_right h ℓ)
    (by omega) zero (fun n d _ _ => split_test_zero ha (Submodule.mem_inf.mp hx).2 start stop n d)
  left
  apply mem_annih.mpr
  intro z hz
  obtain ⟨a, ha'⟩ := split_model (Submodule.mem_inf.mp hz).1
  rw [row_apply, dotProduct_comm, ← row_apply, ho.reflected_pair hu ha' (by omega), pure]
  simp

end RKResearch.Certified.Graded
