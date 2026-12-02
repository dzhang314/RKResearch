module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ThreeOverlap

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Pay the fixed quintic using the marked effective head
and the actual regular quartic; no division at a masked stage. -/
theorem liftFit (x t p q w v l m : K)
    (hp : q=(x-t)*p) (hw : w=m*p) (hv : x*v=l*((x-t)*w)) :
    x*v=(l*m)*q := by
  rw [hv,hw,hp]
  grind only

end RKResearch.DIRK14.M5.ThreeOverlap

#print axioms RKResearch.DIRK14.M5.ThreeOverlap.liftFit
