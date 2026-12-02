module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.LoneHead

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The pre-head constant contact leaves exactly one square after
its affine pieces are killed by the five-node barycentric sum. -/
theorem squareRemainder (m s d : K) :
    (s*m+d)*(m+d) = m*(s*m+d+d*s)+d^2 := by
  grind only

/-- Denominator-free check of the top coefficient after the two
true matrix commutators are subtracted. -/
theorem cubicCoefficient (u s d : K) (hd : d*(1-s)= -u*s) :
    (d-u)*(1-s) = -u := by
  calc
    _ = d*(1-s)-u*(1-s) := by grind only
    _ = _ := by rw [hd]; grind only

end RKResearch.DIRK14.M5.LoneHead

#print axioms RKResearch.DIRK14.M5.LoneHead.squareRemainder
#print axioms RKResearch.DIRK14.M5.LoneHead.cubicCoefficient
