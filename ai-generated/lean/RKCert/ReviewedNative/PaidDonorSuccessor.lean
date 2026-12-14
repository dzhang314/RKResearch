module

public import RKCert.ReviewedNative.PaidDonorRule
public import RKCert.ReviewedNative.TwoRootIntervalWitness
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Witness-to-row adapter. The polynomial producer and the counting
argument need not know each other's representations. -/
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Matrix BigOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {p k : ℕ}

/-- Positive output paths cannot cancel. -/
theorem powered_row_nonneg (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ j, 0 ≤ (b ᵥ* A^k) j := by
  induction k with
  | zero => simpa only [pow_zero, Matrix.vecMul_one] using hb
  | succ k ih =>
    intro j
    rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hA i j)

/-- The tall moment alone supplies a positive clock on each paid support. -/
theorem exists_pos_clock_at_depth (ho : HasOrder p A b) (pay : k+2 ≤ p)
    (hw : ∀ i, 0 ≤ (b ᵥ* A^k) i) :
    ∃ i, 0 < (b ᵥ* A^k) i ∧ 0 < nodes A i := by
  let n : ℕ+ := ⟨k+2, by omega⟩
  have h := ho (tallTree n) (by rw [order_tallTree]; exact pay)
  rw [factorial_tallTree, Φ_tallTree] at h
  change (((k+2).factorial : ℕ) : K) * (b ⬝ᵥ (A^(k+1) *ᵥ 1)) = 1 at h
  rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h
  have pos : 0 < (b ᵥ* A^k) ⬝ᵥ nodes A :=
    pos_of_mul_pos_right ((show (0:K) < 1 from zero_lt_one).trans_eq h.symm) (Nat.cast_nonneg _)
  by_contra no
  apply not_le_of_gt pos
  rw [dotProduct]
  apply Finset.sum_nonpos
  intro i _
  apply le_of_not_gt
  intro hi
  have ci := pos_of_mul_pos_right hi (hw i)
  exact no ⟨i, pos_of_mul_pos_left hi ci.le, ci⟩

/-- A degree-(n−2) interval witness needs only 4n−1+k rooted orders.
Return both the actual tap and membership of its target in the next support. -/
theorem paid_donor_interval_successor {n : ℕ} {i : ι} {l r : K}
    (ho : HasOrder p A b) (hn : 2 ≤ n) (pay : 4*n+k ≤ p+1)
    (hb : ∀ t, 0 ≤ b t) (hA : ∀ t j, 0 ≤ A t j)
    (live : 0 < (b ᵥ* A^k) i) (ci : 0 < nodes A i) (lr : l ≤ r)
    (witness : ∃ Q : K[X], Q.natDegree ≤ n-2 ∧ 0 < mass (intervalFactor l r * Q^2)) :
    ∃ j, 0 < A i j ∧ 0 < (b ᵥ* A^(k+1)) j ∧
      l * nodes A i < nodes A j ∧ nodes A j < r * nodes A i := by
  obtain ⟨Q, deg, pos⟩ := witness
  have gr : (C r - X).natDegree ≤ 1 := by
    rw [← neg_sub, natDegree_neg]
    exact natDegree_X_sub_C_le r
  have paid : (intervalFactor l r * Q^2).natDegree ≤ 2+2*(n-2) :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_X_sub_C_le l) gr)
      (natDegree_pow_le_of_le 2 deg)
  have hw := powered_row_nonneg hb hA k
  have law := paid_donor_exactRule (d := 2+2*(n-2)) ho (by omega) hw live.ne' ci.ne'
  obtain ⟨j, _, ht, hl, hr⟩ := law.exists_pos_in_interval_of_square lr (Q := Q)
    (fun j _ => mul_nonneg (div_nonneg (hA i j) ci.le) (sq_nonneg _)) paid pos
  have tap := (div_pos_iff_of_pos_right ci).mp ht
  refine ⟨j, tap, ?_, (lt_div_iff₀ ci).mp hl, (div_lt_iff₀ ci).mp hr⟩
  rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_pos' (fun t _ => mul_nonneg (hw t) (hA t j))
    ⟨i, Finset.mem_univ i, mul_pos live tap⟩

end RKResearch.Certified.Graded
