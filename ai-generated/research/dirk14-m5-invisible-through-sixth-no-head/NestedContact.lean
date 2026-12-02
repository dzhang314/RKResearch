module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.NestedContact

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The degree-two nested contact forces its affine multiplier
to vanish at the omitted clock, without dividing by its slope. -/
theorem pivotSquare (u0 u1 z : K) :
    (u0+u1*z)*((1-u1)*z-(z+u0)) = -((u0+u1*z)^2) := by
  grind only

/-- Eliminate the true affine pole from the first-two contact
before passing to its homogeneous polynomial evaluation. -/
theorem poleRow (l a b s t : K) (h : s*(l-b)+t*(l-a)=0) :
    (s+t)*l=s*b+t*a := by
  calc
    _ = (s*(l-b)+t*(l-a))+(s*b+t*a) := by grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M5.NestedContact

#print axioms RKResearch.DIRK14.M5.NestedContact.pivotSquare
#print axioms RKResearch.DIRK14.M5.NestedContact.poleRow
