module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OneOneActive

open Lean.Grind
variable {K : Type} [CommRing K]

theorem compensatedMultiply
    (k a r q w t s b total : K)
    (earlier : w*a= -(q*t))
    (later : k*r=b*s*w*total) :
    k*a*r= -(b*s*q*t*total) := by
  calc
    k*a*r = a*(k*r) := by grind only
    _ = (w*a)*b*s*total := by rw [later]; grind only
    _ = -(b*s*q*t*total) := by rw [earlier]; grind only

theorem properDegreeCaps (m j : Nat)
    (early : j≤m) :
    (m-4)-(m-j)=j-4 := by omega

end RKResearch.DIRK14.M5.OneOneActive

#print axioms RKResearch.DIRK14.M5.OneOneActive.compensatedMultiply
#print axioms RKResearch.DIRK14.M5.OneOneActive.properDegreeCaps

