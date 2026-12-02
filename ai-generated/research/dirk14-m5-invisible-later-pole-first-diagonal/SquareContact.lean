module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.SquareContact

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The factorized mixed read produces a square, with no division
by the unknown discrepancy. The two denominator factors are known
nonzero in the real application. -/
theorem factor (read d0 d1 u discrepancy : K)
    (hf : read*d0 = -(u*discrepancy))
    (hu : u*d1 = discrepancy) :
    read*d0*d1 = -(discrepancy^2) := by
  calc
    _ = -(u*discrepancy)*d1 := by rw [hf]
    _ = -(discrepancy*(u*d1)) := by grind only
    _ = _ := by rw [hu]; grind only

end RKResearch.DIRK14.M5.SquareContact

#print axioms RKResearch.DIRK14.M5.SquareContact.factor
