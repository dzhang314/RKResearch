module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InsideOverlap

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Multiplying the canceled terminal fit yields the degree-six
derivative fit even though the marked class is scalar-silent. -/
theorem effective (x r d p s w v : K)
    (hd : d=(x-r)*p) (hp : p= -(s*w))
    (hv : x*v=(x-r)*w) :
    d= -(s*x*v) := by
  calc
    _ = (x-r)*p := hd
    _ = -(s*((x-r)*w)) := by rw [hp]; grind only
    _ = _ := by rw [←hv]; grind only

end RKResearch.DIRK14.M5.InsideOverlap

#print axioms RKResearch.DIRK14.M5.InsideOverlap.effective
