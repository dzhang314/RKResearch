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

/-- The old target-only mask as an actual effective advance. -/
noncomputable def targetClockAdvance (A : Matrix ι ι R) (Q : R[X]) : Matrix ι ι R :=
  Matrix.of (fun i l => A i l * Q.eval (nodes A l))

theorem targetClockAdvance_apply (A : Matrix ι ι R) (Q : R[X]) (i l : ι) :
    targetClockAdvance A Q i l = A i l * Q.eval (nodes A l) := rfl

theorem targetClockAdvance_vecMul (A : Matrix ι ι R) (Q : R[X]) (u : ι → R) :
    u ᵥ* targetClockAdvance A Q = (u ᵥ* A)*evalNodes A Q := by
  funext l
  simp only [Matrix.vecMul_apply_eq_sum, Pi.mul_apply, evalNodes_apply,
    targetClockAdvance_apply, Finset.sum_mul, mul_assoc]

theorem targetClockAdvance_zeroSpace (ho : HasOrder p A b) {Q : R[X]}
    (dQ : Q.natDegree ≤ n) (pay : j+n+1 ≤ p) :
    zeroSpace A j ≤ (zeroSpace A (j+n+1)).comap (mat (targetClockAdvance A Q)) := by
  have applyMat (z : ι → R) :
      mat (targetClockAdvance A Q) z = mat A (evalNodes A Q*z) := by
    funext i
    simp only [mat_apply, Matrix.mulVec_apply_eq_sum, targetClockAdvance_apply,
      Pi.mul_apply, evalNodes_apply, mul_assoc]
  intro z hz
  change mat (targetClockAdvance A Q) z ∈ zeroSpace A (j+n+1)
  rw [applyMat, mul_comm (evalNodes A Q)]
  exact mat_zeroSpace ho (j+n) pay
    (zeroSpace_mul_treeSpace ho (by omega) hz (evalNodes_mem_treeSpace A Q dQ))

/-- Once the effective matrix has a paid grade raise, iterate the
same masked row proof, regardless of how that matrix was assembled. -/
theorem matrix_filtered_row_zeroSpace {E : Matrix ι ι R} {q : ℕ} (ho : HasOrder p A b) {W : R[X]}
    (Wd : W.natDegree ≤ m)
    (raise : ∀ l, l+q+1 ≤ p → zeroSpace A l ≤ (zeroSpace A (l+q+1)).comap (mat E))
    (w : ℕ → ι → R) (first : w 0 = b * evalNodes A W)
    (step : ∀ t, w (t+1) = w t ᵥ* E) (pay : j+m+k*(q+1)+1 ≤ p) :
    zeroSpace A j ≤ (row (w k)).ker := by
  induction k generalizing j with
  | zero =>
    rw [first]
    rw [Nat.zero_mul] at pay
    exact mask_zeroSpace (j := j) ho Wd (by omega) (row_zeroSpace ho (by omega))
  | succ k ih =>
    rw [Nat.succ_mul] at pay
    intro z hz
    have h : row (w k) (mat E z) = 0 :=
      ih (j := j+q+1) (by omega) (raise j (by omega) hz)
    rw [row_apply, mat_apply, Matrix.dotProduct_mulVec] at h
    change row (w (k+1)) z = 0
    rw [step,row_apply]
    exact h

/-- Spend m on the initial mask and n+1 on each later filtered step.
The masks may be different and need not be squares. -/
theorem filtered_row_zeroSpace (ho : HasOrder p A b) {P Q : R[X]}
    (dP : P.natDegree ≤ m) (dQ : Q.natDegree ≤ n) (w : ℕ → ι → R)
    (first : w 0 = b * evalNodes A P)
    (step : ∀ t, w (t+1) = (w t ᵥ* A) * evalNodes A Q)
    (pay : j+m+k*(n+1)+1 ≤ p) :
    zeroSpace A j ≤ (row (w k)).ker :=
  matrix_filtered_row_zeroSpace (E := targetClockAdvance A Q) (q := n) ho dP
    (fun l h => targetClockAdvance_zeroSpace (j := l) ho dQ h) w first
    (fun t => (step t).trans (targetClockAdvance_vecMul A Q (w t)).symm) pay

end RKResearch.Certified.Graded
