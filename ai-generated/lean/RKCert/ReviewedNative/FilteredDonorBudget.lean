module

public import RKCert.ReviewedNative.PaidPositiveDefectObstruction
public import RKCert.ReviewedNative.GradedPrimitives
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The same donor inequality survives polynomial filtering.
This lemma concerns the payment only, not signs or support cardinality. -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open scoped Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p j k m n : ℕ}

theorem mask_zeroSpace (ho : HasOrder p A b) {w : ι → R} {P : R[X]}
    (deg : P.natDegree ≤ m) (pay : m+1 ≤ p)
    (silent : zeroSpace A (j+m) ≤ (row w).ker) :
    zeroSpace A j ≤ (row (w * evalNodes A P)).ker := by
  intro v hv
  have h : row w (v * evalNodes A P) = 0 :=
    silent (zeroSpace_mul_treeSpace ho pay hv (evalNodes_mem_treeSpace A P deg))
  rw [mul_comm v] at h
  change row (w * evalNodes A P) v = 0
  simpa only [row_apply, dotProduct, Pi.mul_apply, mul_assoc] using h

/-- Spend m on the initial mask and n+1 on each later filtered step.
The masks may be different and need not be squares. -/
theorem filtered_row_zeroSpace (ho : HasOrder p A b) {P Q : R[X]}
    (dP : P.natDegree ≤ m) (dQ : Q.natDegree ≤ n) (w : ℕ → ι → R)
    (first : w 0 = b * evalNodes A P)
    (step : ∀ t, w (t+1) = (w t ᵥ* A) * evalNodes A Q)
    (pay : j+m+k*(n+1)+1 ≤ p) :
    zeroSpace A j ≤ (row (w k)).ker := by
  induction k generalizing j with
  | zero =>
    rw [first]
    rw [Nat.zero_mul] at pay
    exact mask_zeroSpace (j := j) ho dP (by omega) (row_zeroSpace ho (by omega))
  | succ k ih =>
    rw [step]
    rw [Nat.succ_mul] at pay
    refine mask_zeroSpace (j := j) ho dQ (by omega) ?_
    intro v hv
    have h : row (w k) (mat A v) = 0 :=
      ih (j := j+n+1) (by omega) (mat_zeroSpace ho (j+n) (by omega) hv)
    rw [row_apply, mat_apply, Matrix.dotProduct_mulVec] at h
    exact h

end RKResearch.Certified.Graded
