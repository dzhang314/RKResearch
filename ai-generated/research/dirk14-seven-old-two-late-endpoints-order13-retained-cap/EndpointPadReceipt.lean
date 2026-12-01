module

public import Init

public section

namespace EndpointPadReceipt

/-- Three source pads from Z10 and two from Z9 in the size-seven space.
    The written real tableau implication is not formalized by this receipt. -/
theorem paddedSizeBounds :
    (List.range 3).all (fun j => decide (7+j+1 ≤ 10 ∧ 5+j ≤ 9)) = true ∧
    (List.range 2).all (fun j => decide (7+j+1 ≤ 9 ∧ 5+j ≤ 8)) = true := by
  decide +kernel

theorem actualMomentBudgets :
    (List.range 6).all (fun j => decide (7+j+1 ≤ 13)) = true ∧
    7+6+1 = 14 := by
  decide +kernel

/-- Joint P6/marker dimensions and the two positive integral degree budgets. -/
theorem interpolationDegrees :
    7+3 > 7+2 ∧ 7+2 > 7+1 ∧
    2+7 < 11-1 ∧ 2+6 < 10-1 ∧ 1+2*6 ≤ 13 := by
  decide +kernel

#print axioms paddedSizeBounds
#print axioms actualMomentBudgets
#print axioms interpolationDegrees

end EndpointPadReceipt
