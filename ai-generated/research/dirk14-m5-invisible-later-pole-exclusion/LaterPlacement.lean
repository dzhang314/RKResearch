module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.LaterPlacement

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Two actual nodal zero contacts may eliminate the shared moving
pole without dividing by any unknown output factor. -/
theorem sharedRoot (l f u v U V : K)
    (h : l*U+u*f=0) (h' : l*V+v*f=0) :
    f*(v*U-u*V)=0 := by
  calc
    _ = U*(l*V+v*f)-V*(l*U+u*f) := by grind only
    _ = _ := by rw [h,h']; grind only

/-- The fifth-node leading comparison uses its actual coefficient,
whether or not that coefficient is zero. -/
theorem leadingContact (l f u v w U : K)
    (h : l*U+u*f=0) (h' : l*v=w) :
    v*u*f+w*U=0 := by
  calc
    _ = v*(l*U+u*f)+(w-l*v)*U := by grind only
    _ = _ := by rw [h, h']; grind only

/-- Identifying the two clocks using the true weighted four-row read. -/
theorem sumProduct (pole missing r : K) :
    (pole-r)*(r-missing)= (pole+missing)*r-pole*missing-r^2 := by
  grind only

end RKResearch.DIRK14.M5.LaterPlacement

#print axioms RKResearch.DIRK14.M5.LaterPlacement.sharedRoot
#print axioms RKResearch.DIRK14.M5.LaterPlacement.leadingContact
#print axioms RKResearch.DIRK14.M5.LaterPlacement.sumProduct
