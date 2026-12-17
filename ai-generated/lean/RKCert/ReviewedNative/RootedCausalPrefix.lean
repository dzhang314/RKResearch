module

public import RKCert.ReviewedNative.RootedCausalRefund
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.RootedRefund

open RKResearch
open scoped BigOperators Matrix

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Separate a non-fitting trace using a physical row supported only on
the observed coordinates. No stage order assumptions enter this step. -/
theorem exists_supported_row_of_no_fit {U : Submodule K (ι → K)} {v : ι → K}
    (P : ι → Prop) (bad : ¬ ∃ u ∈ U, ∀ i, P i → u i = v i) :
    ∃ r : ι → K, (∀ i, ¬ P i → r i = 0) ∧ U ≤ (row r).ker ∧ row r v = 1 := by
  classical
  let cut := LinearMap.funLeft K K (fun i : Subtype P => i.val)
  let W := U.map cut
  have missing : cut v ∉ W := by
    intro hm
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp hm
    exact bad ⟨u, hu, fun i hi => congrFun he ⟨i, hi⟩⟩
  have hf : ∃ φ : Module.Dual K (Subtype P → K), φ ∈ W.dualAnnihilator ∧ φ (cut v) ≠ 0 := by
    by_contra h
    apply missing
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (cut v)).mp
    intro φ hφ
    by_contra hz
    exact h ⟨φ, hφ, hz⟩
  obtain ⟨φ, hφ, hv⟩ := hf
  let ψ := (φ (cut v))⁻¹ • φ.comp cut
  let r : ι → K := fun i => ψ (Pi.single i 1)
  have eval (u : ι → K) : row r u = ψ u := by
    have step (i : ι) : u i • Pi.single i (1 : K) = Pi.single i (u i) := by
      simpa only [smul_eq_mul, mul_one] using (Pi.single_smul' i (u i) (1 : K)).symm
    change ∑ i, ψ (Pi.single i 1) * u i = ψ u
    simp only [← smul_eq_mul (u _) (ψ _), mul_comm (ψ _) (u _), ← map_smul, ← map_sum,
      step, Finset.univ_sum_single]
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i hi
    have empty : cut (Pi.single i (1 : K)) = 0 := by
      funext k
      have hki : k.val ≠ i := fun e => hi (e ▸ k.property)
      change Pi.single (M := fun _ : ι => K) i 1 k.val = 0
      exact Pi.single_eq_of_ne hki 1
    change (φ (cut v))⁻¹ * φ (cut (Pi.single i (1 : K))) = 0
    rw [empty, map_zero, mul_zero]
  · intro u hu
    change row r u = 0
    rw [eval]
    change (φ (cut v))⁻¹ * φ (cut u) = 0
    have quiet := ((Submodule.mem_dualAnnihilator φ).mp hφ) (cut u)
      (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [quiet, mul_zero]
  · rw [eval]
    exact inv_mul_cancel₀ hv

/-- If the actual output row generates the whole dual space under
transpose primitive and reflected clock, there is no invisible joint
eigenvector. The invariant-subspace premise follows in particular from
fullness of the true reflected word span; no scalar word model is needed. -/
theorem joint_mode_eq_zero_of_reflected_generation
    {A : Matrix ι ι K} {b v : ι → K} {a cstar : K}
    (full : ∀ U : Submodule K (ι → K), b ∈ U →
      (∀ w ∈ U, w ᵥ* A ∈ U) →
      (∀ w ∈ U, diag ((1 : ι → K) - nodes A) w ∈ U) → U = ⊤)
    (matEigen : mat A v = a • v)
    (clockEigen : diag (nodes A) v = cstar • v)
    (quiet : row b v = 0) : v = 0 := by
  classical
  let U := (row v).ker
  have flip (w : ι → K) : w ∈ U ↔ row w v = 0 := by
    change v ⬝ᵥ w = 0 ↔ w ⬝ᵥ v = 0
    rw [dotProduct_comm v w]
  have advance (w : ι → K) (hw : w ∈ U) : w ᵥ* A ∈ U := by
    apply (flip _).mpr
    change (w ᵥ* A) ⬝ᵥ v = 0
    rw [← Matrix.dotProduct_mulVec, ← mat_apply, matEigen, dotProduct_smul]
    change a • row w v = 0
    rw [(flip w).mp hw, smul_zero]
  let y : ι → K := 1 - nodes A
  have yEigen : diag y v = (1 - cstar) • v := by
    ext i
    have eq : nodes A i * v i = cstar * v i := congrFun clockEigen i
    change (1 - nodes A i) * v i = (1 - cstar) * v i
    rw [sub_mul, sub_mul, eq]
  have mark (w : ι → K) (hw : w ∈ U) : diag y w ∈ U := by
    apply (flip _).mpr
    have back : row (diag y w) v = row w (diag y v) := by
      change ∑ i, (y i * w i) * v i = ∑ i, w i * (y i * v i)
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [back, yEigen, map_smul, (flip w).mp hw, smul_zero]
  have allRows : U = ⊤ := full U ((flip b).mpr quiet) advance mark
  ext i
  have hi : Pi.single i (1 : K) ∈ U := by rw [allRows]; exact Submodule.mem_top
  simpa only [row_apply, single_dotProduct, one_mul, Pi.zero_apply] using (flip _).mp hi

variable [LinearOrder ι] {A : Matrix ι ι K} {b : ι → K} {p j : ℕ}
  {v : ι → K} {a cstar : K}

/-- In a lower-triangular class excluding this hidden mode for every
order-preserving edited tableau, the original low-grade vectors fit
the prefix through the first possible nonzero correction coordinate. -/
theorem dirk_prefix_fit (ho : HasOrder p A b) (lower : A.IsLowerTriangular)
    (grade : v ∈ treeSpace A j) (clock : diag (nodes A) v = cstar • v) (quiet : row b v = 0)
    (t : ι) (before : ∀ i, i < t → (mat A v - a • v) i = 0)
    (no_mode : ∀ M : Matrix ι ι K, M.IsLowerTriangular → HasOrder p M b →
      nodes M = nodes A → mat M v = a • v → False) :
    ∃ u ∈ treeSpace A (j - 1), ∀ i, i ≤ t → u i = v i := by
  by_contra bad
  obtain ⟨r, support, kill, see⟩ := exists_supported_row_of_no_fit (fun i => i ≤ t) bad
  let d := mat A v - a • v
  have hcor : (Matrix.vecMulVec d r).IsLowerTriangular := by
    intro i k ik
    change d i * r k = 0
    by_cases hi : i < t
    · rw [show d i = 0 from before i hi, zero_mul]
    · rw [support k (not_le.mpr (lt_of_le_of_lt (le_of_not_gt hi) ik)), mul_zero]
  obtain ⟨ord, clk, eig⟩ := refund_preserves_order_and_clocks (a := a) ho grade clock quiet kill see
  exact no_mode _ (edited_lowerTriangular lower hcor) ord clk eig

/-- For a strictly explicit class, only the prefix strictly before the
first possible nonzero correction coordinate can be fitted this way. -/
theorem erk_prefix_fit (ho : HasOrder p A b) (lower : ∀ i k, i ≤ k → A i k = 0)
    (grade : v ∈ treeSpace A j) (clock : diag (nodes A) v = cstar • v) (quiet : row b v = 0)
    (t : ι) (before : ∀ i, i < t → (mat A v - a • v) i = 0)
    (no_mode : ∀ M : Matrix ι ι K, (∀ i k, i ≤ k → M i k = 0) → HasOrder p M b →
      nodes M = nodes A → mat M v = a • v → False) :
    ∃ u ∈ treeSpace A (j - 1), ∀ i, i < t → u i = v i := by
  by_contra bad
  obtain ⟨r, support, kill, see⟩ := exists_supported_row_of_no_fit (fun i => i < t) bad
  let d := mat A v - a • v
  have hcor : ∀ i k, i ≤ k → d i * r k = 0 := by
    intro i k ik
    by_cases hi : i < t
    · rw [show d i = 0 from before i hi, zero_mul]
    · rw [support k (not_lt.mpr (le_trans (le_of_not_gt hi) ik)), mul_zero]
  obtain ⟨ord, clk, eig⟩ := refund_preserves_order_and_clocks (a := a) ho grade clock quiet kill see
  exact no_mode _ (edited_strictLower lower hcor) ord clk eig

end RKResearch.Certified.Graded.RootedRefund
