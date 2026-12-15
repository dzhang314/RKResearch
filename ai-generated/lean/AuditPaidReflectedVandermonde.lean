module

public import RKCert.ReviewedNative.PaidReflectedVandermonde

public section

namespace RKResearch.Certified.PaidReflectedVandermondeAudit

open RingNodeInterpolation
open scoped BigOperators

/-- The empty tail product at `n = 0` is one, over the original ring. -/
theorem singleton_ring {R : Type*} [CommRing R]
    (z : Fin 1 → R) (h : z 0 = 0) : z = 0 := by
  refine ascFactorial_newton_kernel (a := 2) (n := 0) ?_ z ?_
  · simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, isUnit_one]
  · intro i
    simp only [Nat.zero_sub, Nat.ascFactorial_zero, Nat.cast_one, mul_one]
    change (∑ j : Fin 1, z j) = 0
    rw [Fin.sum_univ_one]
    exact h

/-- For `m = 1`, the two reflected kernel rows start at 2 and 3 and
have the denominator pairs (6, 12) and (24, 60). Only 5! is paid. -/
theorem shifted_two_rows {K : Type*} [Field K]
    (paid : IsUnit (120 : K)) (z : Fin 2 → K)
    (h0 : z 0 * (6 : K)⁻¹ + z 1 * (12 : K)⁻¹ = 0)
    (h1 : z 0 * (24 : K)⁻¹ + z 1 * (60 : K)⁻¹ = 0) :
    z = 0 := by
  refine reflected_invAscFactorial_kernel (a := 2) (m := 1) (n := 1)
    (by decide) ?_ z ?_
  · exact paid
  · intro i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.sum_univ_two]
      exact h0
    · intro j
      rw [Fin.eq_zero j, Fin.sum_univ_two]
      exact h1

#print axioms RingNodeInterpolation.ascFactorial_newton_kernel
#print axioms RingNodeInterpolation.reflected_invAscFactorial_kernel
#print axioms singleton_ring
#print axioms shifted_two_rows
#print axioms RingNodeInterpolation.ascFactorial_isUnit_of_factorial

end RKResearch.Certified.PaidReflectedVandermondeAudit
