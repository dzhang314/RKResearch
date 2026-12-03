module

public import RKCert.ReviewedNative.ReverseClockGain
public import RKCert.ReviewedNative.BushyMoments

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Replacing the characteristic-zero reverse primitive uses only the
paid monomial denominators of the actual original rooted output. -/

namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem weighted_reflected_monomial_paid (k : ℕ) (a : K) :
    weightedEval (reflectedClock A) b (monomial k a) = a • reflectedStageWeight A b k := by
  ext i
  simp only [weightedEval_apply, eval_monomial, Pi.smul_apply, smul_eq_mul, reflectedStageWeight]
  ring

private theorem reflected_seed_in_flag (n k : ℕ) (h : k ≤ n) :
    reflectedStageRow A b k ∈ primitiveBack A b n := by
  cases n with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      change firstSeed A b ∈ K ∙ firstSeed A b
      exact Submodule.mem_span_singleton_self _
  | succ n =>
      exact adjointFlag_credit (monomialCredit A b) n (monomial_mem_credit n k h)

/-- The actual primitive discrepancy for a polynomial of degree at most
n belongs to primitiveBack n. The given rooted order supplies precisely
the integer denominators up to n+1. No reversed tableau is asserted. -/
theorem reverse_primitive_flag_paid (ho : HasOrder p A b) (n : ℕ) (pay : n + 1 ≤ p)
    (P : K[X]) (degree : P.natDegree ≤ n) :
    mat A.transpose (weightedEval (reflectedClock A) b P) -
      weightedEval (reflectedClock A) b (primitive P) ∈ primitiveBack A b n := by
  let W := weightedEval (reflectedClock A) b
  let D := (mat A.transpose).comp W - W.comp primitive
  have mono (k : ℕ) (hk : k ≤ n) (a : K) : D (monomial k a) ∈ primitiveBack A b n := by
    have nz : ((k + 1 : ℕ) : K) ≠ 0 :=
      (ho.natCast_isUnit (by omega) (by omega)).ne_zero
    have paid : reflectedStageRow A b k ∈ primitiveBack A b n := reflected_seed_in_flag n k hk
    have h := (primitiveBack A b n).smul_mem (a / ((k + 1 : ℕ) : K)) paid
    rw [reflectedStageRow, smul_sub, smul_smul, div_mul_cancel₀ _ nz] at h
    change mat A.transpose (W (monomial k a)) - W (primitive (monomial k a)) ∈ _
    rw [primitive_monomial, show W = weightedEval (reflectedClock A) b from rfl,
      weighted_reflected_monomial_paid, weighted_reflected_monomial_paid, map_smul]
    exact h
  change D P ∈ _
  rw [P.as_sum_range' (n + 1) (by omega), map_sum]
  exact (primitiveBack A b n).sum_mem fun k hk =>
    mono k (by have := Finset.mem_range.mp hk; omega) _

end
end RKResearch.Certified.Graded.Reverse
