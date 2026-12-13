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

/-- An adjacent weakly triangular window gives an increment in the
actual full rooted-tree defect spaces. No physical origin is required. -/
theorem dirk_zeroSpace_weak_window_jump
    {K : Type*} [Field K] {s p j d k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    (hk : 0 < k) (width : 4*k*k ≤ d+1)
    (primitiveGrade : d ≤ j+1) (momentPay : 2*d+1 ≤ p) (defectPay : j+d+1 ≤ p) :
    finrank K (zeroSpace A j) + k ≤ finrank K (zeroSpace A (j+1)) := by
  have weak : Chronological.WeakCausal (mat A) := by
    intro i v h
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun l hl => h l hl.le), h i le_rfl, mul_zero]
  obtain ⟨P, triangular⟩ := zeroSpace_has_weak_residualBand weak ho
    primitiveGrade momentPay defectPay
  have increment := Chronological.residualBand_rank_of_weak_width hk width P triangular
  have incRank := Submodule.finrank_mono (zeroSpace_mono A (Nat.le_succ j))
  omega

end RKResearch.Certified.Graded
