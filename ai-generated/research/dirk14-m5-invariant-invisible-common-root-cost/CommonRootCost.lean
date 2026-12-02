module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.CommonRootCost

open Lean.Grind
variable {K : Type} [CommRing K]

/-- At a common root, a single head with no clean class cannot supply
the ordinary Lobatto residue. No division by its signed q read. -/
theorem residue (g s w q a b beta : K)
    (hq : g*q= -(s*(w*q)))
    (hb : a*w=b*q)
    (hr : g*(a-beta)= -(s*b*q)) :
    g*w*beta=0 := by
  have hhead : g*w*a= -(s*b*q*w) := by
    calc
      _ = g*(a*w) := by grind only
      _ = b*(g*q) := by rw [hb]; grind only
      _ = _ := by rw [hq]; grind only
  calc
    _ = g*w*a - (g*(a-beta))*w := by grind only
    _ = _ := by rw [hhead,hr]; grind only

/-- A root of the ordinary multiplier restores the full fixed
Lobatto pool even at an actually overlapped clock. -/
theorem zeroMultiplier (g s b q a beta : K)
   (hb : b=0) (h : g*(a-beta)= -(s*b*q)) : g*(a-beta)=0 := by
  rw [h,hb]; grind only

end RKResearch.DIRK14.M5.CommonRootCost

#print axioms RKResearch.DIRK14.M5.CommonRootCost.residue
#print axioms RKResearch.DIRK14.M5.CommonRootCost.zeroMultiplier
