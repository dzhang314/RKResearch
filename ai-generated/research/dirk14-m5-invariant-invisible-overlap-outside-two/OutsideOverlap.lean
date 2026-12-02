module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OutsideOverlap

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Top coefficient of the cleared cubic as the scalar
shape parameter tends formally to infinity. -/
theorem leadingHull (x : K) :
    60*x^3-144*x^2+108*x-24 = 12*(x-1)^2*(5*x-2) := by
  grind only

/-- Its primitive quotient retains at least the same
double root; hence the top determinant vanishes exactly. -/
theorem leadingPrimitive (x : K) :
    12*x^4-36*x^3+36*x^2-12*x = 12*x*(x-1)^3 := by
  grind only

end RKResearch.DIRK14.M5.OutsideOverlap

#print axioms RKResearch.DIRK14.M5.OutsideOverlap.leadingHull
#print axioms RKResearch.DIRK14.M5.OutsideOverlap.leadingPrimitive
