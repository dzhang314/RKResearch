module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.RawCubicSuffix

open Lean.Grind
variable {K : Type} [CommRing K]

theorem rawFourth (a u : K) :
    3*u^2*(u-a)-3*u*(u-a)*(2*u-a) = -3*u*(u-a)^2 := by grind only

theorem secondClassContact (a b : K) :
    (3*b^2*(b-a)^2-b^2*(2*b-3*a)*(2*b-a))
       =b^3*(2*a-b) := by grind only

theorem primitiveP (a y : K) :
    3*y^4-6*a*y^3+3*a^2*y^2 = 3*y^2*(y-a)^2 := by grind only

end RKResearch.DIRK14.RawCubicSuffix

#print axioms RKResearch.DIRK14.RawCubicSuffix.rawFourth
#print axioms RKResearch.DIRK14.RawCubicSuffix.secondClassContact
