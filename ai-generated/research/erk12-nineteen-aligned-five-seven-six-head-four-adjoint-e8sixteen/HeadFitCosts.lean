module
public import Init

@[expose] public section

namespace ERK12.ProtectedFourAdjointHeadFit

/-- Both polynomials use at most nine degrees before the ten-site comparison. -/
theorem comparisonCost (r u m s : Nat) (hr : r ≤ 2) (hu : u ≤ 7)
    (hm : m ≤ 4) (hs : s ≤ 5) : r + u ≤ 9 ∧ m + s ≤ 9 := by
  omega

/-- Once the quotient is earned, either a quadratic divisor or a fourth-degree
genuine complement independently bounds its degree by three. -/
theorem fittedDegreeCost (r p m : Nat) (hs : r + p ≤ 5) (hu : m + p ≤ 7)
    (h : r = 2 ∨ m = 4) : p ≤ 3 := by
  omega

/-- The genuine mixed product and the two genuine marked advances
fit different actual grade caps. -/
theorem actualCosts :
    3 + 5 = 8 ∧ 2 + 5 = 7 ∧ 3 + 1 + 1 ≤ 6 ∧
    3 + 2 + 1 ≤ 6 ∧ 5 + 1 ≤ 6 := by
  decide

end ERK12.ProtectedFourAdjointHeadFit
