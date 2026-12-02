module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M3Repair

open Lean.Grind
variable {K : Type} [CommRing K]

theorem leadingReadCancellation (m h c : K) : (m-c*h) + h*c = m := by
  grind only

theorem remainingCubic (z g t a h : K) :
    z-g*t^2*h+h*(g*t*a) = z+g*t*(a-t)*h := by grind only

theorem twoSiteWeightsCleared (c0 c1 a : K) :
    (a*c0-c1)+c1 = a*c0 := by grind only

theorem signedDegrees :
    (List.range 3).map (fun j => (j,j+1,j+2)) =
      [(0,1,2),(1,2,3),(2,3,4)] := by decide

end RKResearch.DIRK14.M3Repair

#print axioms RKResearch.DIRK14.M3Repair.remainingCubic
#print axioms RKResearch.DIRK14.M3Repair.signedDegrees
