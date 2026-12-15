module

public import RKCert.ReviewedNative.ACWordForkAdjunction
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

private theorem HasACWordOrder.forward_defect_annih_model (ho : HasACWordOrder p A b)
    (pay : h+ℓ+1 ≤ p) : acWordZeroSpace A h ≤ annih (reverseWordModel A b ℓ) := by
  intro x hx
  apply mem_annih.mpr
  intro y hy
  obtain ⟨w, hw⟩ := split_model hy
  rw [row_apply, dotProduct_comm, ← row_apply,
    ho.reflected_pair (u:=0) (by simpa using hx) hw (by omega)]
  simp

private theorem HasACWordOrder.reverse_defect_annih_model (ho : HasACWordOrder p A b)
    (pay : h+ℓ+1 ≤ p) : reverseWordDefect A b ℓ ≤ annih (forwardWordModel A h) := by
  cases ℓ with
  | zero => exact bot_le
  | succ ℓ =>
    exact (primitiveBack_acWord_annih ho h ℓ (by omega)).trans
      (annih_antitone (forwardWordModel_le A h))

private abbrev ComplementaryModelCrossing
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (h ℓ : ℕ) : Prop :=
  let X := forwardWordModel A h ⊓ (volterra A).ker
  let Y := reverseWordModel A b ℓ ⊓ annih (volterra A).range
  ∀ i : Fin s, ∀ x ∈ X, ∀ y ∈ Y,
    (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) → x ∈ annih Y ∨ y ∈ annih X

private abbrev NonpureModelExclusion
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (h ℓ : ℕ) : Prop :=
  ∀ (i : Fin s) {x y : Fin s → K} {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K},
    x ∈ (volterra A).ker →
    (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) →
    x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h →
    y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ →
    x ∉ acWordZeroSpace A h → y ∉ reverseWordDefect A b ℓ → False

private theorem HasACWordOrder.complementary_crossing_of_nonpure_exclusion
    (ho : HasACWordOrder p A b) (pay : h+ℓ+1 ≤ p)
    (exclude : NonpureModelExclusion A b h ℓ) : ComplementaryModelCrossing A b h ℓ := by
  intro i x hx y hy start stop
  by_cases fpure : x ∈ acWordZeroSpace A h
  · exact Or.inl (annih_antitone inf_le_left (ho.forward_defect_annih_model pay fpure))
  by_cases rpure : y ∈ reverseWordDefect A b ℓ
  · exact Or.inr (annih_antitone inf_le_left (ho.reverse_defect_annih_model pay rpure))
  obtain ⟨u, hu⟩ := split_model (Submodule.mem_inf.mp hx).1
  obtain ⟨w, hw⟩ := split_model (Submodule.mem_inf.mp hy).1
  exact (exclude i (Submodule.mem_inf.mp hx).2 start stop hu hw fpure rpure).elim

private theorem HasACWordOrder.complementary_zero_sites_of_nonpure_exclusion
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (pay : h+ℓ+1 ≤ p)
    (exclude : NonpureModelExclusion A b h ℓ) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card :=
  volterra_complementary_cut ha inf_le_right inf_le_right
    (ho.complementary_crossing_of_nonpure_exclusion pay exclude)

private theorem HasACWordOrder.ordinary_complementary_crossing
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) :
    ComplementaryModelCrossing A b h ℓ := by
  apply ho.complementary_crossing_of_nonpure_exclusion (by omega)
  intro i x y u w ker start stop hu hw fpure rpure
  have live : w ≠ 0 := fun z => rpure (by simpa [z] using hw)
  have pure := ho.reflected_primitive_separates hu hw (le_max_left h ℓ) (le_max_right h ℓ)
    (by omega) live (fun n d _ _ => complementary_split_test_zero ha ker
      start stop (reflectedClock A) d (n-d))
  exact fpure (by simpa [pure] using hu)

/-- Equation (3) on the polynomial-plus-defect spaces. The reverse kernel
is written as the annihilator of the Volterra image, with no adjoint tableau. -/
theorem HasACWordOrder.complementary_zero_sites (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card :=
  volterra_complementary_cut ha inf_le_right inf_le_right (ho.ordinary_complementary_crossing ha pay)

/-- Bound the joint model kernel by a uniform budget on the actual
principal square ranks. Only the usual one-primitive window is used. -/
theorem HasACWordOrder.complementary_square_budget (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) {z : ℕ}
    (budget : ∀ t ≤ s, s ≤ z + volterraCutSquareRank A t) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ z := by
  obtain ⟨t, ht, cap⟩ := volterra_complementary_square_cut
    (X:=forwardWordModel A h ⊓ (volterra A).ker)
    (Y:=reverseWordModel A b ℓ ⊓ annih (volterra A).range)
    ha inf_le_right inf_le_right (ho.ordinary_complementary_crossing ha pay)
  have count := budget t ht
  omega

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

/-- Distinct nonzero oriented clocks on one side of the crossing. -/
noncomputable def endpointTailClockValues {ι R : Type*} [Fintype ι] [Zero R]
    (r : ι → R) (side : ι → Prop) : Finset R := by
  classical
  exact ((Finset.univ.filter side).image r).erase 0

/-- Field interface for the chronological clock sets. -/
noncomputable def endpointTailClocks (r : Fin s → K) (side : Fin s → Prop) : Finset K :=
  endpointTailClockValues r side

/-- A zero-preserving map can identify clocks or move them to the
excluded endpoint, but cannot introduce new off-endpoint clocks. -/
theorem endpointTailClockValues_card_map_le {ι R L : Type*} [Fintype ι] [Zero R] [Zero L]
    (f : R → L) (zero : f 0 = 0) (r : ι → R) (side : ι → Prop) :
    (endpointTailClockValues (f ∘ r) side).card ≤ (endpointTailClockValues r side).card := by
  classical
  have cover : endpointTailClockValues (f ∘ r) side ⊆ (endpointTailClockValues r side).image f := by
    intro x hx
    rw [endpointTailClockValues] at hx ⊢
    obtain ⟨live, source⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp source
    have ni : r i ≠ 0 := fun z => live (eq.symm.trans (by change f (r i) = 0; rw [z, zero]))
    exact Finset.mem_image.mpr ⟨r i,
      Finset.mem_erase.mpr ⟨ni, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩, eq⟩
  exact (Finset.card_le_card cover).trans Finset.card_image_le

/-- Count distinct non-clock-one values strictly after each explicit
clock-one stage. Reflection preserves distinctness. -/
def ForwardEndpointTailCap (A : Matrix (Fin s) (Fin s) K) (cap : ℕ) : Prop :=
  ∀ i : Fin s, A i i = 0 → nodes A i = 1 →
    (endpointTailClocks (reflectedClock A) (i < ·)).card ≤ cap

/-- Count distinct nonzero clocks strictly before each explicit
clock-zero stage, the tail in reverse chronology. -/
def ReverseEndpointTailCap (A : Matrix (Fin s) (Fin s) K) (cap : ℕ) : Prop :=
  ∀ i : Fin s, A i i = 0 → nodes A i = 0 → (endpointTailClocks (nodes A) (· < i)).card ≤ cap

private abbrev MonomialMomentWindow (u : Fin (h+1) → K) (ℓ : ℕ) : Prop :=
  ∃ j : Fin (ℓ+1), reflectedMoment u j.val ≠ 0 ∧
    ∀ d, 0 < d → d ≤ h → reflectedMoment u (d+j.val) = 0

private theorem critical_monomial_window {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}
    {scale : K} (live : scale ≠ 0) (mono : ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0)
    (mass : ∀ d ≤ h, (∑ j, w j * reflectedMoment u (d+j.val)) = scale * (0:K)^d) :
    MonomialMomentWindow u ℓ := by
  classical
  obtain ⟨j, wlive, off⟩ := mono
  have single (d : ℕ) (hd : d ≤ h) :
      w j * reflectedMoment u (d+j.val) = scale * (0:K)^d := by
    rw [← mass d hd]
    symm
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    intro k _ ne
    rw [off k ne, zero_mul]
  refine ⟨j, ?_, ?_⟩
  · intro z
    exact live (by simpa only [Nat.zero_add, z, mul_zero, pow_zero, mul_one]
      using (single 0 (Nat.zero_le h)).symm)
  · intro d hd dh
    have read := single d dh
    rw [zero_pow (ne_of_gt hd), mul_zero] at read
    exact (mul_eq_zero.mp read).resolve_left wlive

private theorem HasACWordOrder.moment_window_excluded_by_tail (ho : HasACWordOrder p A b)
    (positive : 1 ≤ ℓ) (pay : 2*h+ℓ+1 ≤ p) {u : Fin (h+1) → K} {r μ : Fin s → K}
    (side : Fin s → Prop) (cap : (endpointTailClocks r side).card ≤ h)
    (support : ∀ i, ¬side i → r i ≠ 0 → μ i = 0)
    (read : ∀ n ≤ h+ℓ, (∑ i, μ i * (r i)^n) = reflectedMoment u n)
    (window : MonomialMomentWindow u ℓ) : False := by
  classical
  obtain ⟨j, jlive, rest⟩ := window
  have degree : max (j.val+h) (h+1) ≤ h+ℓ := max_le (by have := j.isLt; omega) (by omega)
  apply jlive
  refine reflected_moment_window_zero_of_clock_cap
    (fun _ hn hp => (ho.hasQuadratureOrder.isUnit hn hp).ne_zero) (by omega)
    u r μ (endpointTailClocks r side) cap ?_ ?_ (fun n hn => read n (hn.trans degree)) rest
  · rw [endpointTailClocks]
    exact Finset.notMem_erase _ _
  · intro i ne off
    apply support i ?_ ne
    intro inside
    apply off
    rw [endpointTailClocks]
    exact Finset.mem_erase.mpr ⟨ne,
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, inside⟩, rfl⟩⟩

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

private theorem HasACWordOrder.reflected_crossing_mass (ho : HasACWordOrder p A b)
    (pay : 2*h+ℓ+1 ≤ p) {i : Fin s} {x y : Fin s → K}
    {u : Fin (h+1) → K} {w : Fin (ℓ+1) → K}
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (hx : x - (∑ k, u k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h)
    (hy : y - (∑ j, w j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b ℓ)
    (d : ℕ) (hd : d ≤ h) :
    (∑ j, w j * reflectedMoment u (d+j.val)) = (y i * x i) * (reflectedClock A i)^d :=
  (ho.reflected_clock_pair hx hy d (by omega)).symm.trans
    (complementary_clock_overlap start stop _ d)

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
  have split (n d : ℕ) (hd : d ≤ n) (hn : n < h) :
      (∑ j, w j / ((d+j.val+1 : ℕ) : K) * reflectedMoment u (n+1+j.val)) = 0 :=
    (ho.reflected_primitive_pair hx hy n d hd (by omega)).symm.trans
      (complementary_split_test_zero ha ker start stop (reflectedClock A) d (n-d))
  obtain ⟨live, clock, leading, mono⟩ :=
    reflected_critical_exception (fun _ hn hp => (ho.hasQuadratureOrder.isUnit hn hp).ne_zero)
      less pay u w ulive wlive (y i * x i) (reflectedClock A i)
      (ho.reflected_crossing_mass pay start stop hx hy) split
  exact ⟨complementary_overlap_explicit ha ker start live,
    (sub_eq_zero.mp clock).symm, live, leading, mono⟩

private theorem HasACWordOrder.complementary_zero_sites_of_mirrored_exclusion
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (exclude : ∀ (i : Fin s) (x y : Fin s → K) (v : Fin (ℓ+1) → K) (u : Fin (h+1) → K),
      x ∈ (volterra A).ker → (∀ j, j < i → x j = 0) → (∀ j, i < j → y j = 0) →
      x ∈ acWordSpace A ℓ →
      x - (∑ j, v j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ →
      y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h →
      (A i i = 0 ∧ nodes A i = 0 ∧ y i * x i ≠ 0 ∧ (∑ k, u k) ≠ 0 ∧
        ∃ j, v j ≠ 0 ∧ ∀ k ≠ j, v k = 0) → False) :
    finrank K (forwardWordModel A ℓ ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b h ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  apply ho.complementary_zero_sites_of_nonpure_exclusion ha (by omega)
  intro i x y w u ker start stop hw hu fpure rpure
  obtain ⟨v, ev⟩ := exists_weighted_clock_reflection (reflectedClock A) (1 : Fin s → K) w
  obtain ⟨q, eq⟩ := exists_weighted_clock_reflection (reflectedClock A) b u
  rw [reflectedClock, sub_sub_cancel] at ev eq
  have fx : x - (∑ j, v j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ := by
    rw [show (∑ j, v j • nodes A ^ j.val) = ∑ j, w j • reflectedClock A ^ j.val by
      simpa only [one_mul] using ev]
    exact hw
  have ry : y - (∑ k, q k • directStageWeight A b k.val) ∈ reverseWordDefect A b h := by
    change y - (∑ k, q k • (b * nodes A ^ k.val)) ∈ reverseWordDefect A b h
    rwa [eq]
  have vlive : v ≠ 0 := fun z => fpure (by simpa [z] using fx)
  have qlive : q ≠ 0 := fun z => rpure (by simpa [z] using ry)
  exact exclude i x y v q ker start stop (mem_acWordSpace_of_reflected_model hw) fx ry
    (ho.mirrored_crossing_exception ha less pay ker start stop fx ry qlive vlive)

/-- The actual explicit last live stage at clock one rules out the
higher-reverse critical crossing. Both kernel losses are still charged to
the original diagonal sites, and no reversed tableau is introduced. -/
theorem HasACWordOrder.complementary_zero_sites_of_terminal_anchor (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p) {t : Fin s}
    (last : LastActive b t) (diagonal : A t t = 0) (clock : nodes A t = 1) :
    finrank K (forwardWordModel A ℓ ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b h ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  apply ho.complementary_zero_sites_of_mirrored_exclusion ha less pay
  rintro i x y _ q _ _ stop _ _ ry ⟨_, ci, live, lead, _⟩
  have tail := last.dirk_reverseWordDefect_tail_of_explicit_one ha diagonal clock h ry
  have it : i ≤ t := by
    by_contra! e
    have z := mem_tailZero.mp tail i e.le
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, directStageWeight,
      last.after i e, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero] at z
    exact live (by rw [z, zero_mul])
  have lt : i < t := lt_of_le_of_ne it (by
    intro e
    rw [e, clock] at ci
    exact one_ne_zero ci)
  have z := mem_tailZero.mp tail t le_rfl
  simp only [Pi.sub_apply, stop t lt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    directStageWeight, clock, one_pow, mul_one, ← Finset.sum_mul, zero_sub, neg_eq_zero] at z
  exact (mul_ne_zero lead last.live) z

/-- In reverse chronology the initial clock-zero block becomes the final
oriented clock-one block. Only explicit clock-zero overlaps matter; no
distinguished nonzero weight or terminal-stage premise is required. -/
theorem HasACWordOrder.complementary_zero_sites_of_initial_clock_zero_block
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (block : ∀ i : Fin s, A i i = 0 → nodes A i = 0 → ∀ j, j ≤ i → nodes A j = 0) :
    finrank K (forwardWordModel A ℓ ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b h ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  apply ho.complementary_zero_sites_of_mirrored_exclusion ha less pay
  rintro i _ y _ u _ _ stop _ _ ry ⟨explicit, ci, _, lead, _⟩
  have pure := ho.mirrored_model_zero_of_clock_zero_support (by omega) ry
    (fun j nz => stop j (lt_of_not_ge (fun le => nz (block i explicit ci j le))))
  exact lead (by simp [pure])

/-- The literal zero first row anchors the larger forward model. The
only possible nonpure overlap is at clock one and must lie strictly
later, so the first row reads its vanishing leading evaluation. -/
theorem HasACWordOrder.complementary_zero_sites_of_zero_first_row [NeZero s]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (first : ∀ j, A 0 j = 0)
    (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  have c0 : nodes A 0 = 0 := by simp [nodes, Matrix.mulVec, dotProduct, first]
  have r0 : reflectedClock A (0 : Fin s) = 1 := by simp [reflectedClock, c0]
  apply ho.complementary_zero_sites_of_nonpure_exclusion ha (by omega)
  intro i x y u w ker start stop hx hy fpure rpure
  have ulive : u ≠ 0 := fun z => fpure (by simpa [z] using hx)
  have wlive : w ≠ 0 := fun z => rpure (by simpa [z] using hy)
  obtain ⟨_, ci, _, lead, _⟩ := ho.reflected_crossing_exception ha less pay ker start stop hx hy
    ulive wlive
  have before : (0 : Fin s) < i := lt_of_le_of_ne (Fin.zero_le i) (by
    intro e
    rw [← e, c0] at ci
    exact zero_ne_one ci)
  have anch : (x - (∑ k, u k • reflectedClock A ^ k.val)) 0 = 0 :=
    LinearMap.mem_ker.mp (acWordZeroSpace_at_zero_row first h hx)
  simp only [Pi.sub_apply, start 0 before, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.pow_apply, r0, one_pow, mul_one, zero_sub, neg_eq_zero] at anch
  exact lead anch

/-- One paid root join excludes the reverse-larger endpoint crossing
when the literal first row vanishes, without a clock-count hypothesis. -/
theorem HasACWordOrder.complementary_zero_sites_of_reverse_zero_first_row_fork [NeZero s]
    (ho : HasACWordOrder p A b) {q : ℕ} (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (first : ∀ j, A 0 j = 0)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p) (forkPay : h+2*ℓ+1 ≤ q) :
    finrank K (forwardWordModel A ℓ ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b h ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  have c0 : nodes A 0 = 0 := by simp [nodes, Matrix.mulVec, dotProduct, first]
  apply ho.complementary_zero_sites_of_mirrored_exclusion ha less pay
  rintro i x y v u _ start stop raw fx ry ⟨_, ci, live, lead, _⟩
  have before : (0 : Fin s) < i := lt_of_le_of_ne (Fin.zero_le i) (by
    intro e
    subst i
    have pure := ho.mirrored_model_zero_of_clock_zero_support (by omega) ry
      (fun j nz => stop j (lt_of_le_of_ne (Fin.zero_le j) (fun ej => nz (by rw [← ej, ci]))))
    exact lead (by simp [pure]))
  let P : Fin s → K := ∑ j, v j • nodes A ^ j.val
  have at0 : (x - P) 0 = 0 :=
    LinearMap.mem_ker.mp (acWordZeroSpace_at_zero_row first ℓ fx)
  have P0 : P 0 = 0 := by
    simpa only [Pi.sub_apply, start 0 before, zero_sub, neg_eq_zero] using at0
  have Pi0 : P i = 0 := by
    have e : P i = P 0 := by
      simp only [P, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, ci, c0]
    rwa [e]
  have quiet : row y ((x - P)*x) = 0 :=
    fork.direct_model_wordDefect_mul_zero (h:=h) (a:=ℓ) (l:=ℓ) ry (by omega) fx raw
  rw [sub_mul, map_sub, sub_eq_zero] at quiet
  have square : row y (x*x) = (y i*x i)*x i := by
    change row y (diag x x) = _
    simpa only [pow_one] using complementary_clock_overlap start stop x 1
  have mixed : row y (P*x) = (y i*x i)*P i := by
    change row y (diag P x) = _
    simpa only [pow_one] using complementary_clock_overlap start stop P 1
  rw [square, mixed, Pi0, mul_zero] at quiet
  exact (mul_ne_zero live (fun e => live (by rw [e, mul_zero]))) quiet

/-- A small off-clock-one suffix excludes a nonpure critical crossing
with larger forward grade, without any literal initial row. -/
theorem HasACWordOrder.complementary_zero_sites_of_forward_endpoint_tail
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (count : ForwardEndpointTailCap A h) :
    finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  apply ho.complementary_zero_sites_of_nonpure_exclusion ha (by omega)
  intro i x y u w ker start stop hx hy fpure rpure
  have ulive : u ≠ 0 := fun z => fpure (by simpa [z] using hx)
  have wlive : w ≠ 0 := fun z => rpure (by simpa [z] using hy)
  obtain ⟨explicit, ci, live, _, mono⟩ := ho.reflected_crossing_exception ha less pay
    ker start stop hx hy ulive wlive
  have ri : reflectedClock A i = 0 := by simp [reflectedClock, ci]
  have window : MonomialMomentWindow u ℓ := critical_monomial_window live mono
    (fun d hd => by simpa only [ri] using ho.reflected_crossing_mass pay start stop hx hy d hd)
  refine ho.moment_window_excluded_by_tail positive pay (r:=reflectedClock A)
    (μ:=fun k => b k * x k) (i < ·) (count i explicit ci) ?_ ?_ window
  · intro k side ne
    have before : k < i := lt_of_le_of_ne (le_of_not_gt side)
      (fun eq => ne (by rw [eq, ri]))
    rw [start k before, mul_zero]
  · intro n hn
    exact ho.reflected_model_moment hx n (by omega)

/-- A small off-clock-zero prefix excludes a nonpure critical crossing
with larger reverse grade, using the actual reverse row and original clocks. -/
theorem HasACWordOrder.complementary_zero_sites_of_reverse_endpoint_tail
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (count : ReverseEndpointTailCap A h) :
    finrank K (forwardWordModel A ℓ ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b h ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ (zeroDiagonalSites A Finset.univ).card := by
  apply ho.complementary_zero_sites_of_mirrored_exclusion ha less pay
  rintro i x y v u ker start stop _ fx ry ⟨explicit, ci, live, _, mono⟩
  have mass := (ho.mirrored_crossing_moments ha pay ker start stop fx ry).1
  have window : MonomialMomentWindow u ℓ := critical_monomial_window live mono
    (fun d hd => by simpa only [ci] using mass d hd)
  refine ho.moment_window_excluded_by_tail positive pay (r:=nodes A) (μ:=y)
    (· < i) (count i explicit ci) ?_ ?_ window
  · intro k side ne
    exact stop k (lt_of_le_of_ne (le_of_not_gt side) (fun eq => ne (by rw [← eq, ci])))
  · intro n hn
    exact ho.mirrored_model_moment ry n (by omega)

end RKResearch.Certified.Graded
