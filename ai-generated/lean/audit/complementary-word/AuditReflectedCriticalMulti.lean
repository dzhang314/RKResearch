module

import RKCert.ReviewedNative.ComplementaryMoments

open RKResearch.Certified.Graded.Chronological
open scoped BigOperators

-- Exactly the one-grade-smaller budget when the larger grade is h.
-- No origin evaluation is required when at least two labels are live.
example {K : Type*} [Field K] {p h ℓ t : ℕ}
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k : K) ≠ 0)
    (hl : ℓ < h) (sz : t+2 ≤ ℓ+1) (pay : 2*h+ℓ+1 ≤ p)
    (J : Fin (t+2) → ℕ) (inj : Function.Injective J) (labels : ∀ j, J j ≤ ℓ)
    (u : Fin (h+1) → K) (w : Fin (t+2) → K) (live : ∀ j, w j ≠ 0)
    (scale z : K)
    (mass : ∀ d, 0 < d → d ≤ h →
      (∑ j, w j * reflectedMoment u (d + J j)) = scale * z^d)
    (split : ∀ n b : ℕ, b ≤ n → n < h →
      (∑ j, w j / ((b + J j + 1 : ℕ) : K) *
        reflectedMoment u (n + 1 + J j)) = 0) : u = 0 :=
  reflected_critical_multi_separates nz J inj (by omega)
    (fun j => by have := labels j; omega) u w live scale z mass split

#check @isolate_reflected_moments
#check @isolate_reflected_moments_with_ones
#check @reflected_primitive_separates
#check @reflected_critical_multi_separates

#print axioms isolate_reflected_moments
#print axioms isolate_reflected_moments_with_ones
#print axioms reflected_primitive_separates
#print axioms reflected_critical_multi_separates
