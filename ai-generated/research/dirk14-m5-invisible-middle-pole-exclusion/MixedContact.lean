module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.MixedContact

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The fixed quadratic equation is homogenized even when the
coefficient of the early head clock vanishes. -/
theorem quadratic (a b xi u v w : K)
    (h : a = xi*b) (hq : u+v*xi+w*xi^2=0) :
    u*b^2+v*a*b+w*a^2=0 := by
  calc
    _ = b^2*(u+v*xi+w*xi^2) := by rw [h]; grind only
    _ = _ := by rw [hq]; grind only

theorem cubic (a b xi u v w z : K)
    (h : a = xi*b) (hq : u+v*xi+w*xi^2+z*xi^3=0) :
    u*b^3+v*a*b^2+w*a^2*b+z*a^3=0 := by
  calc
    _ = b^3*(u+v*xi+w*xi^2+z*xi^3) := by rw [h]; grind only
    _ = _ := by rw [hq]; grind only

end RKResearch.DIRK14.M5.MixedContact

#print axioms RKResearch.DIRK14.M5.MixedContact.quadratic
#print axioms RKResearch.DIRK14.M5.MixedContact.cubic
