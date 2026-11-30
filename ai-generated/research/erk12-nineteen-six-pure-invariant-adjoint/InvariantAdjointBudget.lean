module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.InvariantAdjointBudget

/-- Clearing the first two primitive equations in the third gives the
same double root at the first scored clock without a distinctness guard. -/
theorem rankOnePrimitiveFactor (t x : Int) :
    3 * t ^ 2 * x - x ^ 3 - 2 * t * x * (2 * t - x) =
      -x * (x - t) ^ 2 := by
  grind

theorem paidReimbursement (r m d prefixCount u : Nat)
    (hr : r ≤ 6) (hCount : prefixCount + m + 1 = 17)
    (hLate : m ≤ d + 1) (hCore : u + d ≤ 6 - r) :
    8 + r ≤ prefixCount - u - 1 := by
  omega

end RKCert.Research.ERK12.InvariantAdjointBudget
