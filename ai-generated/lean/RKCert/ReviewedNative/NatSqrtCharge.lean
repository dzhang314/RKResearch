module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A finite integer square-root charge -/

namespace RKResearch.Certified.NatSqrtCharge

/-- The literal charge from the greedy blocks, without a real integral
or an asymptotic estimate in the statement. -/
def sqrtCharge (N : ℕ) : ℕ := ∑ m ∈ Finset.range N, Nat.sqrt (4*m)

theorem sqrtCharge_mono {N M : ℕ} (h : N≤M) : sqrtCharge N≤sqrtCharge M := by
  unfold sqrtCharge
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr h
  · intro _ _ _
    exact Nat.zero_le _

theorem sqrtCharge_slice_le {s n N : ℕ} (h : s+n≤N) :
    (∑ j ∈ Finset.range n, Nat.sqrt (4*(s+j))) ≤ sqrtCharge N := by
  apply le_trans _ (sqrtCharge_mono h)
  unfold sqrtCharge
  rw [Finset.sum_range_add]
  exact Nat.le_add_left _ _

private theorem sqrtCharge_partial_square (k r : ℕ) (cap : r≤2*k+1) :
    (∑ j ∈ Finset.range r, Nat.sqrt (4*(k*k+j))) ≤ r*(2*k+1) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range r, (2*k+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have lt : 4*(k*k+j)<(2*(k+1))*(2*(k+1)) := by nlinarith only [hj',cap]
      have step := Nat.sqrt_lt.mpr lt
      omega
    _ = _ := by simp

private theorem three_mul_sqrtCharge_square (k : ℕ) : 3*sqrtCharge (k*k)≤4*k*k*k := by
  induction k with
  | zero => simp [sqrtCharge]
  | succ k ih =>
    rw [show (k+1)*(k+1)=k*k+(2*k+1) by ring,
      sqrtCharge, Finset.sum_range_add]
    change 3*(sqrtCharge (k*k)+(∑ j ∈ Finset.range (2*k+1), Nat.sqrt (4*(k*k+j))))≤_
    have block := sqrtCharge_partial_square k (2*k+1) le_rfl
    nlinarith only [ih,block]

/-- The exact integer envelope has the leading 4/3 square-root sum
coefficient. Full blocks k²,…,(k+1)²−1 carry at most (2k+1)²,
and only one partial block remains. -/
theorem three_mul_sqrtCharge_le (N : ℕ) : 3*sqrtCharge N ≤ 4*N*(Nat.sqrt N+1) := by
  let k := Nat.sqrt N
  have low : k*k≤N := Nat.le_sqrt.mp le_rfl
  have high : N < (k+1)*(k+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self k)
  let r := N-k*k
  have join : k*k+r=N := Nat.add_sub_of_le low
  have tail : r≤2*k := by
    rw [show (k+1)*(k+1)=k*k+2*k+1 by ring] at high
    omega
  have cross : r*(2*k)≤(2*k)*(2*k) := Nat.mul_le_mul_right _ tail
  have charge := sqrtCharge_partial_square k r (by omega)
  have full := three_mul_sqrtCharge_square k
  change 3*sqrtCharge N≤4*N*(k+1)
  rw [← join, sqrtCharge, Finset.sum_range_add]
  change 3*(sqrtCharge (k*k)+(∑ j ∈ Finset.range r, Nat.sqrt (4*(k*k+j))))≤_
  nlinarith only [charge,full,cross,Nat.zero_le r]

end RKResearch.Certified.NatSqrtCharge
