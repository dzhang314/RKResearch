module

public import Init

public section

namespace FourPadDegreeReceipt

/-- Finite arithmetic for the four actual padded placements. -/
theorem actualActionDegrees :
    (List.range 4).all (fun p =>
      decide (7+p+1 ≤ 11 ∧ 5+p ≤ 10)) = true := by
  decide +kernel

/-- Original moment and positivity bounds, paired with their node counts. -/
theorem exactMomentDegrees :
    6 + 7 ≤ 13 ∧ 2 + 7 < 11 - 1 ∧
    1 + 2*6 ≤ 13 ∧ 2 + 6 < 10 - 1 := by
  decide +kernel

/-- Coefficients of the integrated test (U²-1)(U-u)² in ascending u. -/
theorem exactTestIntegral :
    ([(1:Rat)/5-1/3, 0, 1/3-1] : List Rat) =
    [-2/15, 0, -2/3] := by
  decide +kernel

#print axioms actualActionDegrees
#print axioms exactMomentDegrees
#print axioms exactTestIntegral

end FourPadDegreeReceipt
