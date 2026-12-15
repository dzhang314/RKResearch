module

public import RKCert.ReviewedNative.ACWordComplementaryMoments
public import RKCert.ReviewedNative.ComplementaryCut

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Complementary zero-diagonal count on the two physical model spaces -/

namespace RKResearch.Certified.Graded

open Module Reverse Chronological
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

private theorem volterra_crossing_product_zero (ha : A.IsLowerTriangular)
    {i : Fin s} {x : Fin s → K} (hx : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) : A i i * x i = 0 := by
  have pivot := volterra_pivot ha i x start
  rw [LinearMap.mem_ker.mp hx, Pi.zero_apply] at pivot
  by_cases hi : A i i = 0
  · rw [hi, zero_mul]
  rw [(mul_eq_zero.mp pivot.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hi)), mul_zero]

/-- No choice of clock is needed to kill a single primitive across a
support crossing. A surviving shared coordinate must be explicit. -/
theorem complementary_split_test_zero (ha : A.IsLowerTriangular)
    {i : Fin s} {x y : Fin s → K} (hx : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (c : Fin s → K) (outer inner : ℕ) :
    row y (diag (c ^ outer) (mat A (diag (c ^ inner) x))) = 0 := by
  have vanish := volterra_crossing_product_zero ha hx start
  change (∑ j, y j * ((c ^ outer) j *
    ∑ k, A j k * ((c ^ inner) k * x k))) = 0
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
    (by omega) zero (fun n d _ _ => complementary_split_test_zero ha (Submodule.mem_inf.mp hx).2
      start stop (reflectedClock A) d (n-d))
  left
  apply mem_annih.mpr
  intro z hz
  obtain ⟨a, ha'⟩ := split_model (Submodule.mem_inf.mp hz).1
  rw [row_apply, dotProduct_comm, ← row_apply, ho.reflected_pair hu ha' (by omega), pure]
  simp

/-- A diagonal action at a crossing reads precisely the shared coordinate. -/
theorem complementary_clock_overlap {i : Fin s} {x y : Fin s → K}
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (c : Fin s → K) (d : ℕ) :
    row y (diag (c ^ d) x) = (y i * x i) * (c i)^d := by
  simp only [row_apply, dotProduct, diag_apply, Pi.pow_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · ac_rfl
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with ji | ij
    · rw [start j ji, mul_zero, mul_zero]
    · rw [stop j ij, zero_mul]

/-- If a crossing contributes a nonzero product, the overlap stage is explicit. -/
theorem complementary_overlap_explicit (ha : A.IsLowerTriangular)
    {i : Fin s} {x y : Fin s → K} (hx : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (live : y i * x i ≠ 0) : A i i = 0 := by
  apply (mul_eq_zero.mp (volterra_crossing_product_zero ha hx start)).resolve_right
  intro z
  exact live (by rw [z, mul_zero])

/-- Critical physical tests with the larger-grade model in reverse chronology.
The original primitive is used throughout; the mirrored reflected clock is c. -/
theorem HasACWordOrder.mirrored_crossing_moments (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : 2*h+ℓ+1 ≤ p)
    {i : Fin s} {x y : Fin s → K} {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}
    (ker : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h) :
    (∀ d ≤ h, (∑ j, w j * reflectedMoment u (d+j.val)) =
      (y i * x i) * (nodes A i)^d) ∧
    (∀ n d : ℕ, d ≤ n → n < h →
      (∑ j, w j / ((d+j.val+1 : ℕ) : K) * reflectedMoment u (n+1+j.val)) = 0) := by
  constructor
  · intro d hd
    exact (ho.mirrored_clock_pair hx hy d (by omega)).symm.trans
      (complementary_clock_overlap start stop _ d)
  · intro n d hd hn
    exact (ho.mirrored_primitive_pair hx hy n d hd (by omega)).symm.trans
      (complementary_split_test_zero ha ker start stop (nodes A) (n-d) d)

/-- If both mirrored models are nonpure, the only possible critical
crossing is explicit at oriented clock one (original clock zero), with
monomial opposite model and nonzero leading evaluation. -/
theorem HasACWordOrder.mirrored_crossing_exception (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    {i : Fin s} {x y : Fin s → K} {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}
    (ker : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (ulive : u ≠ 0) (wlive : w ≠ 0) :
    A i i = 0 ∧ nodes A i = 0 ∧ y i * x i ≠ 0 ∧ (∑ k, u k) ≠ 0 ∧
      ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0 := by
  obtain ⟨mass, split⟩ := ho.mirrored_crossing_moments ha pay ker start stop hx hy
  obtain ⟨live, clock, leading, mono⟩ :=
    reflected_critical_exception (fun _ hn hp => (ho.hasQuadratureOrder.isUnit hn hp).ne_zero)
      less pay u w ulive wlive (y i * x i) (nodes A i) mass split
  exact ⟨complementary_overlap_explicit ha ker start live, clock, live, leading, mono⟩

/-- In the unmirrored orientation the same crossing exception is
explicit at original clock one. -/
theorem HasACWordOrder.reflected_crossing_exception (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    {i : Fin s} {x y : Fin s → K} {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}
    (ker : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (ulive : u ≠ 0) (wlive : w ≠ 0) :
    A i i = 0 ∧ nodes A i = 1 ∧ y i * x i ≠ 0 ∧ (∑ k, u k) ≠ 0 ∧
      ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0 := by
  have mass (d : ℕ) (hd : d ≤ h) :
      (∑ j, w j * reflectedMoment u (d+j.val)) = (y i * x i) * (reflectedClock A i)^d :=
    (ho.reflected_clock_pair hx hy d (by omega)).symm.trans
      (complementary_clock_overlap start stop _ d)
  have split (n d : ℕ) (hd : d ≤ n) (hn : n < h) :
      (∑ j, w j / ((d+j.val+1 : ℕ) : K) * reflectedMoment u (n+1+j.val)) = 0 :=
    (ho.reflected_primitive_pair hx hy n d hd (by omega)).symm.trans
      (complementary_split_test_zero ha ker start stop (reflectedClock A) d (n-d))
  obtain ⟨live, clock, leading, mono⟩ :=
    reflected_critical_exception (fun _ hn hp => (ho.hasQuadratureOrder.isUnit hn hp).ne_zero)
      less pay u w ulive wlive (y i * x i) (reflectedClock A i) mass split
  exact ⟨complementary_overlap_explicit ha ker start live,
    (sub_eq_zero.mp clock).symm, live, leading, mono⟩

end RKResearch.Certified.Graded
