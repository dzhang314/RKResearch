module

import RKCert.ReviewedNative.FiniteCauchy

open RKResearch.Certified.Graded
open scoped BigOperators

-- The two uses are the same shape: t−1 reciprocal rows on a t-label
-- support, or h moments plus the evaluation of ∑ aₖ(1−x)^k at x=0.
example {K : Type*} [Field K] {n : ℕ}
    (x : Fin n → K) (y a : Fin (n+1) → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (away : ∀ i j, x i + y j ≠ 0)
    (mass : (∑ j, a j) = 0) (tests : ∀ i, (∑ j, a j / (x i + y j)) = 0) :
    a = 0 := by
  funext j
  exact cauchy_kernel_with_ones x y a hx hy away mass tests j

#check @cauchy_kernel
#check @cauchy_kernel_with_ones
#print axioms cauchy_kernel
#print axioms cauchy_kernel_with_ones
