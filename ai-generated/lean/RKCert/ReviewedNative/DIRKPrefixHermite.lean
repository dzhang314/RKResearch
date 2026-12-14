module

public import RKCert.ReviewedNative.ClockBlockDetection
import RKCert.ReviewedNative.OrderedNodalGain

@[expose] public section

/-! # Inclusive (diagonal-retaining) native Hermite rank gains
The sample lift is simultaneous on every row through and including the
last detecting row.  Including this row costs one clock degree compared
with a strictly triangular tableau. All defects below are native. -/
namespace RKResearch.Certified.Graded

open Polynomial RKCert.Endpoint Module
open scoped Matrix Classical

variable {K : Type*} [Field K] [CharZero K] {s p j : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The detecting maps are built on the same actual tableau. The input
and its lift agree through the last selected row, so the diagonal is
retained; no hypothesis about diagonal entries is made. -/
theorem dirk_inclusive_hermite_family (ha : A.IsLowerTriangular)
    (U : Submodule K (Fin s → K)) (mask : MaskInvariant (nodes A) U)
    {r : ℕ} (pos : 0<r) (count : r≤(failedNodes (nodes A) 1 U s).card) :
    ∃ L D : (Fin r → K) →ₗ[K] (Fin s → K),
      (∀ q, L q∈U) ∧
      (∀ q, ∃ P : K[X], P.natDegree≤2*r ∧
        D q = evalNodes A (primitive P) - mat A (evalNodes A P) + mat A (L q)) ∧
      (∀ q, D q∈U → q=0) := by
  have causal : InclusiveCausal (mat A) := by
    intro i x y eq
    rw [mat_apply,mat_apply,Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ≤ i
    · rw [eq l hl]
    · rw [ha (lt_of_not_ge hl),zero_mul,zero_mul]
  obtain ⟨L,D,hL,hD,sep⟩ :=
    exists_inclusive_hermite_family (nodes A) 1 U (mat A) causal mask pos count
  refine ⟨L,D,hL,fun q => ?_,sep⟩
  obtain ⟨P,hp,e⟩ := hD q
  have ev (R : K[X]) : weightedEval (nodes A) 1 R = evalNodes A R := by ext i; simp
  exact ⟨P,by omega,by simpa only [ev,formalPrimitive_eq_native] using e⟩

/-- A clock-invariant subspace of genuine F_j costs j/2 *extra* dimensions
in F_(j+1). The space need not be invariant under the tableau itself. -/
theorem dirk_forward_invariant_outgoing (ha : A.IsLowerTriangular)
    (ho : HasOrder p A b) (pay : j+1≤p) (U : Submodule K (Fin s → K))
    (hUF : U≤zeroSpace A j) (inv : ∀ v∈U, diag (nodes A) v∈U) :
    finrank K U + j/2 ≤ finrank K (zeroSpace A (j+1)) := by
  have mono := hUF.trans (zeroSpace_mono A (Nat.le_succ _))
  by_cases zero : j/2=0
  · simpa [zero] using Submodule.finrank_mono mono
  have mask := clock_mask_invariant inv
  have count := paid_failed_clock_blocks ho pay hUF mask (r:=j/2) (by omega)
  obtain ⟨L,D,hL,hD,sep⟩ := dirk_inclusive_hermite_family ha U mask (Nat.pos_of_ne_zero zero) count
  apply finrank_add_of_independent_mod mono D _ sep
  intro q
  obtain ⟨P,hp,hd⟩ := hD q
  rw [hd]
  apply (zeroSpace A (j+1)).add_mem _ (mat_zeroSpace ho j pay (hUF (hL q)))
  simpa only [neg_sub] using (zeroSpace A (j+1)).neg_mem (primitive_defect A P (by omega : P.natDegree≤j))

/-- If it is the *higher* space F_(j+1) that is clock-invariant, the
same physical sample pays j/2 dimensions from F_j into F_(j+1). -/
theorem dirk_forward_invariant_incoming (ha : A.IsLowerTriangular)
    (ho : HasOrder p A b) (pay : j+2≤p)
    (inv : ∀ v∈zeroSpace A (j+1), diag (nodes A) v∈zeroSpace A (j+1)) :
    finrank K (zeroSpace A j) + j/2 ≤ finrank K (zeroSpace A (j+1)) := by
  let U := zeroSpace A (j+1)
  have mono := zeroSpace_mono A (Nat.le_succ j)
  by_cases zero : j/2=0
  · simpa [zero] using Submodule.finrank_mono mono
  have mask := clock_mask_invariant inv
  have count := paid_failed_clock_blocks ho (j:=j+1) (by omega) (le_refl U) mask (r:=j/2) (by omega)
  obtain ⟨L,D,hL,hD,sep⟩ := dirk_inclusive_hermite_family ha U mask (Nat.pos_of_ne_zero zero) count
  apply finrank_add_of_independent_mod mono L hL
  intro q hq
  apply sep
  obtain ⟨P,hp,hd⟩ := hD q
  rw [hd]
  apply U.add_mem _ (mat_zeroSpace ho j (by omega) hq)
  simpa only [neg_sub] using U.neg_mem (primitive_defect A P (by omega : P.natDegree≤j))

end RKResearch.Certified.Graded
