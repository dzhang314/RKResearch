module

public import RKCert.ReviewedNative.StageCovarianceReadout
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.StageCovariance

open FiniteRootedTree
open scoped Matrix BigOperators

variable {I R : Type*} [Fintype I] [CommRing R]
variable {A B S : Matrix I I R}

/-- Checked adjoint transport on the literal clock fibres. Right cancellation
is supplied by the invertible pooling row edit. -/
private theorem pooled_adjoint_of_original
    (intertwine : B * S = S * A) {w b : I → R} (pair : w ᵥ* S = b)
    (cancel : Function.Injective (fun x : I → R => x ᵥ* S))
    (coupled : ∀ i j, S i j ≠ 0 →
      (B *ᵥ (1 : I → R)) i = (A *ᵥ (1 : I → R)) j)
    (adjoint : b ᵥ* A = b - b * (A *ᵥ (1 : I → R))) :
    w ᵥ* B = w - w * (B *ᵥ (1 : I → R)) := by
  classical
  let cA : I → R := A *ᵥ (1 : I → R)
  let cB : I → R := B *ᵥ (1 : I → R)
  have clock_pair : (w * cB) ᵥ* S = b * cA := by
    funext j
    calc
      ((w * cB) ᵥ* S) j = (∑ i : I, w i * S i j) * cA j := by
        rw [Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : S i j = 0
        · simp only [h, mul_zero, zero_mul]
        · rw [Pi.mul_apply, show cB i = cA j from coupled i j h, mul_right_comm]
      _ = (b * cA) j := by
        rw [← Matrix.vecMul_apply_eq_sum w S j, pair, Pi.mul_apply]
  apply cancel
  calc
    (w ᵥ* B) ᵥ* S = b ᵥ* A := by
      rw [Matrix.vecMul_vecMul, intertwine, ← Matrix.vecMul_vecMul, pair]
    _ = (w - w * cB) ᵥ* S := by
      rw [Matrix.sub_vecMul, pair, clock_pair]
      exact adjoint

section Rows

variable [LinearOrder I]

/-- Slopes are needed only within the support of this particular row. -/
private theorem pooled_gamma_affine_row (one : S *ᵥ (1 : I → R) = 1)
    (i : I) (z u v : I → R) (l m : R)
    (hu : ∀ j k, S i j ≠ 0 → S i k ≠ 0 → u j - u k = l * (z j - z k))
    (hv : ∀ j k, S i j ≠ 0 → S i k ≠ 0 → v j - v k = m * (z j - z k)) :
    gamma S u v i = (l * m) * gamma S z z i := by
  classical
  rw [gamma_row S one u v i, gamma_row S one z z i, mul_neg]
  refine congrArg Neg.neg ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j < k
  · by_cases hj : S i j = 0
    · simp only [ite_eq_left h, hj, zero_mul, mul_zero]
    · by_cases hk : S i k = 0
      · simp only [ite_eq_left h, hk, mul_zero, zero_mul]
      · simp only [ite_eq_left h, hu j k hj hk, hv j k hj hk]
        ring
  · simp only [ite_eq_right h, mul_zero]

/-- Weighted agreement for an already checked same-clock pooling map.
Here `z` is the local feature extended by zero outside the pooled groups,
`edited` marks the recipient rows, and `w` is the pooled weight.
The mean test is rowwise after pooling; the second moment is one original
global read. The new adjoint identity is derived, not assumed. -/
theorem elementaryWeight_eq_pooled_sameClock
    {d : ℕ} (hd : 1 ≤ d) (one : S *ᵥ (1 : I → R) = 1) (intertwine : B * S = S * A)
    (edited : I → Prop) (a : R)
    (fixed : ∀ i, ¬ edited i → ∀ x : I → R, (S *ᵥ x) i = x i)
    (clock : ∀ i, edited i → (B *ᵥ (1 : I → R)) i = a)
    (coupled : ∀ i j, S i j ≠ 0 →
      (B *ᵥ (1 : I → R)) i = (A *ᵥ (1 : I → R)) j)
    (cancel : Function.Injective (fun x : I → R => x ᵥ* S))
    (flat : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ d →
      ∀ i, SupportConstant S i (Φ u A))
    (z : I → R) (slope : FiniteRootedTree → R)
    (affine : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ d + 2 →
      ∀ i, edited i → ∀ j k, S i j ≠ 0 → S i k ≠ 0 →
        Φ u A j - Φ u A k = slope u * (z j - z k))
    (w b : I → R) (pair : w ᵥ* S = b)
    (adjoint : b ᵥ* A = b - b * (A *ᵥ (1 : I → R)))
    (mean : ∀ i, w i * (S *ᵥ z) i = 0) (second : b ⬝ᵥ (z * z) = 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * d + 2) :
    w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A := by
  classical
  let c : I → R := B *ᵥ (1 : I → R)
  let g : I → R := gamma S z z
  have gscale (u v : FiniteRootedTree) (hu : (u.order : ℕ) ≤ d + 2)
      (hv : (v.order : ℕ) ≤ d + 2) :
      gamma S (Φ u A) (Φ v A) = (slope u * slope v) • g := by
    funext i
    change gamma S (Φ u A) (Φ v A) i =
      (slope u * slope v) * gamma S z z i
    by_cases hi : edited i
    · exact pooled_gamma_affine_row one i z (Φ u A) (Φ v A) (slope u) (slope v)
        (affine u hu i hi) (affine v hv i hi)
    · simp only [gamma, Pi.sub_apply, Pi.mul_apply, fixed i hi, sub_self, mul_zero]
  have mean_square : w ⬝ᵥ ((S *ᵥ z) * (S *ᵥ z)) = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.mul_apply, ← mul_assoc, mean i, zero_mul]
  have hg : w ⬝ᵥ g = 0 := by
    change w ⬝ᵥ ((S *ᵥ z) * (S *ᵥ z) - (S *ᵥ (z * z))) = 0
    rw [dotProduct_sub, mean_square, Matrix.dotProduct_mulVec, pair, second, sub_zero]
  have cg : c * g = a • g := by
    funext i
    by_cases hi : edited i
    · simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, show c i = a from clock i hi]
    · have hgi : g i = 0 := by
        simp only [g, gamma, Pi.sub_apply, Pi.mul_apply, fixed i hi, sub_self]
      simp only [Pi.mul_apply, Pi.smul_apply, hgi, mul_zero, smul_zero]
  have hclock : w ⬝ᵥ (c * g) = 0 := by
    rw [cg, dotProduct_smul, hg, smul_zero]
  have hadj : w ᵥ* B = w - w * c :=
    pooled_adjoint_of_original intertwine pair cancel coupled adjoint
  have hmove : (w * c) ⬝ᵥ g = w ⬝ᵥ (c * g) := by
    simp only [dotProduct, Pi.mul_apply, mul_assoc]
  have hstep : w ⬝ᵥ (B *ᵥ g) = 0 := by
    rw [Matrix.dotProduct_mulVec, hadj, sub_dotProduct, hmove, hg, hclock, sub_zero]
  refine elementaryWeight_eq_two_grade_readout hd one intertwine flat w b pair ?_ ?_ t ht
  · intro u v hu hv hsum
    rw [gscale u v (by omega) (by omega), dotProduct_smul, hg, smul_zero]
  · intro u v hu hv
    rw [gscale u v (by omega) (by omega)]
    constructor
    · rw [Matrix.mulVec_smul, dotProduct_smul, hstep, smul_zero]
    · rw [mul_smul_comm, dotProduct_smul, hclock, smul_zero]

end Rows
end RKResearch.Certified.StageCovariance
