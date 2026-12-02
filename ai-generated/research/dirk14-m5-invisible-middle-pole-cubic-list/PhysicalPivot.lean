module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.PhysicalPivot

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The first nonzero physical input has a zero diagonal if its
nonzero pivot has an inverse and its negative square contact vanishes. -/
theorem squareContact (diag pivot pi : K) (hinv : pivot*pi=1)
    (h : -(diag^2*pivot)=0) :
    diag^2=0 := by
  calc
    diag^2 = diag^2*(pivot*pi) := by rw [hinv]; grind only
    _ = (diag^2*pivot)*pi := by grind only
    _ = 0 := by grind only

/-- The local two-row factor identity used before a Sylvester
rank-two degeneracy is saturated. -/
theorem twoFactors (t a b c d : K) :
    (t*a)*(t*d)-(t*b)*(t*c) = t^2*(a*d-b*c) := by
  grind only

end RKResearch.DIRK14.M5.PhysicalPivot

#print axioms RKResearch.DIRK14.M5.PhysicalPivot.squareContact
#print axioms RKResearch.DIRK14.M5.PhysicalPivot.twoFactors
