module

import RKCert.ReviewedNative.ComplementaryMoments

open RKResearch.Certified.Graded.Chronological
open scoped BigOperators

-- This is the scalar shape of the outstanding one-term branch, with
-- the origin observation expressed as polynomial evaluation at y = 1.
example {K : Type*} [Field K] {p h j : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0) (pay : 2*h+j+1 ≤ p)
    (u : Fin (h+1) → K) (w : K) (live : w ≠ 0)
    (origin : (∑ k, u k * (1 : K)^k.val) = 0)
    (split : ∀ n < h, w / ((j+1 : ℕ) : K) * reflectedMoment u (n+1+j) = 0) :
    u = 0 := by
  refine reflected_moments_zero_of_anchor (d := j+1) nz (by omega) u ?_ ?_
  · simpa only [one_pow, mul_one] using origin
  · intro i
    have h0 := split i.val i.isLt
    have factor : w / ((j+1 : ℕ) : K) ≠ 0 := div_ne_zero live (nz _ (by omega) (by omega))
    rw [show i.val+1+j = j+1+i.val by omega] at h0
    exact (mul_eq_zero.mp h0).resolve_left factor

#check @paid_natCast_injective
#check @paid_cauchy_with_ones
#check @reflected_moments_zero_of_anchor
#check @isolate_reflected_moments
#check @reflected_primitive_separates

#print axioms paid_natCast_injective
#print axioms paid_cauchy_with_ones
#print axioms reflected_moments_zero_of_anchor
#print axioms isolate_reflected_moments
#print axioms reflected_primitive_separates
