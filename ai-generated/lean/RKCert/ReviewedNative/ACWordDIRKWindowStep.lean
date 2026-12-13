module

public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.StagePadding

import RKCert.ReviewedNative.Chronological.DIRKWindowStep
import Lean.Elab.Tactic.Omega

public section

/-! # A weak DIRK clock-window jump using only A,C word order -/
namespace RKResearch.Certified.Graded

open RKResearch Module
open scoped Matrix

/-- Any physical zero row saves one clock moment. The window then advances
between actual word defect grades, without imposing its anchor on the
chronological compression. -/
theorem dirk_acWord_anchored_weak_window_jump
    {K : Type*} [Field K] {s p j d k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K} {o : Fin (s+1)}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder p A b) (zeroRow : ∀ i, A o i = 0)
    (hk : 0 < k) (width : 4*k*k ≤ d+1)
    (primitiveGrade : d ≤ j+1) (momentPay : 2*d ≤ p) (defectPay : j+d ≤ p) :
    finrank K (acWordZeroSpace A j) + k ≤ finrank K (acWordZeroSpace A (j+1)) := by
  have one : 1 ≤ k := by omega
  have dpos : 0 < d := by
    have lower : 4*1*1 ≤ 4*k*k := Nat.mul_le_mul (Nat.mul_le_mul_left 4 one) one
    omega
  exact dirk_weak_window_jump_of_graded_separation ha
    (U:=acWordZeroSpace A j) (V:=acWordZeroSpace A (j+1)) (d:=d)
    (acWordZeroSpace_mono A (Nat.le_succ j)) (mat_acWordZeroSpace h j (by omega))
    (diag_acWordZeroSpace A j) hk width
    (fun _ hn hd => (h.hasQuadratureOrder.isUnit hn (by omega)).ne_zero)
    (coeff_separated_acWord_zero_row h zeroRow momentPay defectPay)
    (fun i => acWordZeroSpace_mono A (by have := i.isLt; omega)
      (monomialStageDefect_mem_acWordZeroSpace A i.val))

end RKResearch.Certified.Graded

namespace RKResearch.Certified.StagePadding

open RKResearch.Certified.Graded

/-- Appending isolated zero stages preserves and reflects the cleared
word equations because the elementary weights are unchanged. -/
theorem hasACWordOrder_zeroPad_iff
    {R : Type*} [CommSemiring R] {s n p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (h : s ≤ n) :
    HasACWordOrder p (zeroPadMatrix A n) (zeroPadVec b n) ↔ HasACWordOrder p A b := by
  unfold HasACWordOrder
  simp only [dotProduct_Φ_zeroPad A b h]

end RKResearch.Certified.StagePadding
