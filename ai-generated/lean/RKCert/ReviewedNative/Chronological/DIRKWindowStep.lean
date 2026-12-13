module

public import RKCert.ReviewedNative.GradedSeparation
public import Mathlib.LinearAlgebra.Matrix.Block

import RKCert.ReviewedNative.ChangeCoefficients
import RKCert.ReviewedNative.Chronological.GradedStep
import RKCert.ReviewedNative.Chronological.LargeBandRank
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded

open RKResearch Module
open scoped Matrix

/-- A separated weakly triangular clock window forces a rank jump
between the two supplied defect spaces. -/
theorem dirk_weak_window_jump_of_graded_separation
    {K : Type*} [Field K] {s d k : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
    (ha : A.IsLowerTriangular) {U V : Submodule K (Fin (s+1) → K)}
    (inc : U ≤ V) (matGrade : U ≤ V.comap (mat A)) (diagGrade : U ≤ V.comap (diag (nodes A)))
    (hk : 0 < k) (width : 4*k*k ≤ d+1)
    (units : ∀ n : ℕ, 0 < n → n ≤ d → (n:K) ≠ 0)
    (separation : ∀ a : Fin (d+1) → K, coeffEval A d a ∈ U → a = 0)
    (seed : ∀ i : Fin d, monomialStageDefect A i.val ∈ V) :
    finrank K U + k ≤ finrank K V := by
  have weak : Chronological.WeakCausal (mat A) := by
    intro i v h
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun l hl => h l hl.le), h i le_rfl, mul_zero]
  obtain ⟨P, triangular⟩ := weak_residualBand_of_graded_separation weak
    inc matGrade diagGrade units separation seed
  have increment := Chronological.residualBand_rank_of_weak_width hk width P triangular
  have incRank := Submodule.finrank_mono inc
  omega

/-- An adjacent weakly triangular window gives an increment in the
actual full rooted-tree defect spaces. No physical origin is required. -/
theorem dirk_zeroSpace_weak_window_jump
    {K : Type*} [Field K] {s p j d k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    (hk : 0 < k) (width : 4*k*k ≤ d+1)
    (primitiveGrade : d ≤ j+1) (momentPay : 2*d+1 ≤ p) (defectPay : j+d+1 ≤ p) :
    finrank K (zeroSpace A j) + k ≤ finrank K (zeroSpace A (j+1)) :=
  dirk_weak_window_jump_of_graded_separation ha (U:=zeroSpace A j) (V:=zeroSpace A (j+1)) (d:=d)
    (zeroSpace_mono A (Nat.le_succ j)) (mat_zeroSpace ho j (by omega)) (diag_zeroSpace A j)
    hk width (fun _ hn hd => (ho.natCast_isUnit hn (by omega)).ne_zero)
    (coeff_defect_separated_paid ho momentPay (by omega))
    (fun i => zeroSpace_mono A (by have := i.isLt; omega) (monomialStageDefect_mem A i.val))

end RKResearch.Certified.Graded
