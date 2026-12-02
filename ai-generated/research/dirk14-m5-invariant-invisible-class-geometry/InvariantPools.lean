module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InvariantPools

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Combine actual residue identities without dividing by a
possibly zero terminal factor on a physical clock. -/
theorem combined (g s b r q w : K)
    (hq : g*q= -(s*w)) (hr : g*r= -(s*b*q)) :
    g^2*r=s^2*b*w := by
  calc
    _=g*(g*r) := by grind only
    _= -(s*b)*(g*q) := by rw [hr]; grind only
    _=_ := by rw [hq]; grind only

theorem cleanContact (b w q a : K) (h : b*w=q*a) (hw : w=0) :
    q*a=0 := by
  rw [←h,hw]; grind only

end RKResearch.DIRK14.M5.InvariantPools

#print axioms RKResearch.DIRK14.M5.InvariantPools.combined
#print axioms RKResearch.DIRK14.M5.InvariantPools.cleanContact
