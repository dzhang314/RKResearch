module

import RKCert.ReviewedNative.ProtectedTail
import RKCert.ReviewedNative.SDIRKReusableCohorts
import Lean.Elab.Tactic.Omega

open RKResearch RKResearch.Certified RKResearch.Certified.TwoOrderMomentTail
  RKResearch.Certified.TwoDonorDense RKResearch.Certified.SDIRKReusableCohorts FiniteRootedTree
open scoped Matrix FiniteRootedTree BigOperators

/-- This exact consumer uses n−1 actual adjoint matrix row receipts
and an n+1 input decoder cap, not n rows or an old order of 2n+1. -/
private theorem odd_tail_from_matrix_receipts
    {ι η K : Type*} [Fintype ι] [Fintype η] [Field K] [CharZero K] {n : ℕ}
    {A : Matrix ι ι K} {b : ι → K}
    {U : Matrix η ι K} {B : Matrix η η K} {w c : η → K}
    (hn : 1 ≤ n) (hold : HasOrder (2*n-1) A b)
    (hquad : ∀ j : ℕ, j < 2*n+1 → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (hfeed : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ n+1 →
      U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
      ((1 / (t.order : K)) : K) • c^(t.order : ℕ))
    (G H : Matrix (Fin (n-1)) (Fin ((n-1)+1)) K)
    (hG : momentRows (n-1) w c * B = G * momentRows ((n-1)+1) w c)
    (hH : momentRows (n-1) w c * U = H * momentRows ((n-1)+1) b (clocks A))
    (gdegree : ∀ j k, j.val+1 < k.val → G j k = 0)
    (hdegree : ∀ j k, j.val ≤ k.val → H j k = 0)
    (scalar : ∀ (j : Fin (n-1)) (m : ℕ), n+1 < m → m+j.val+1 ≤ 2*n+1 →
      (m : K) * (∑ k : Fin ((n-1)+1), G j k * (1 / ((m+k.val : ℕ) : K)) +
        ∑ k : Fin ((n-1)+1), H j k * (1 / ((m+k.val : ℕ) : K))) =
          1 / ((m+j.val+1 : ℕ) : K)) :
    HasOrder (2*n+1) (tableau A U B) (Sum.elim 0 w) := by
  have paidOld : HasOrder (2*n+1-2) A b := by
    rwa [show 2*n+1-2=2*n-1 by omega]
  exact tail_hasOrder_of_ranges (by omega) (by omega) paidOld hquad hfeed
    ⟨G,H,gdegree,hdegree,adjoint_rows_from_matrices G H hG hH,scalar⟩

#check @tail_hasOrder
#check @protected_pure
#check @protected_bank_action
#check @GradedAdjoints
#check @tail_hasOrder_of_ranges
#check @odd_tail_from_matrix_receipts
#check @head_pureAt_iff
#check @pureAt_of_paid_predecessor
#check @pureAt_of_decoded_predecessor
#check @recent_eligible_capacity
#check @exists_nonconsuming_schedule
#check @retained_stage_increment

#print axioms tail_hasOrder
#print axioms tail_hasOrder_of_ranges
#print axioms odd_tail_from_matrix_receipts
#print axioms head_pureAt_iff
#print axioms pureAt_of_paid_predecessor
#print axioms pureAt_of_decoded_predecessor
#print axioms recent_eligible_capacity
#print axioms exists_nonconsuming_schedule
#print axioms retained_stage_increment
