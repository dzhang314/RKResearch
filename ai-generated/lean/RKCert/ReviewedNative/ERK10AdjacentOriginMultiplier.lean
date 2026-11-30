module

public import Init

@[expose] public section
namespace RKResearch.ERK10AdjacentOriginMultiplier
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K]

/-- Eliminating the true proportional ghost port from the two live
primitive equations leaves the indicated actual old 5←4 tap. -/
theorem secondClock (x y a r g h : K)
    (h4 : 3*h=2*x*g) (h2 : 2*g*r+2*x*a=y^2)
    (h3 : 3*h*r+3*x^2*a=y^3) :
    x^2*a=y^2*(y-x) := by
  calc
    _ = (3*h*r+3*x^2*a)-x*(2*g*r+2*x*a) := by rw [h4]; grind only
    _ = _ := by rw [h2,h3]; grind only

/-- A paid square and a paid first mass at a regular singleton
origin force its nonzero amplitude to be one over a field. -/
theorem singletonOrigin (b p : K) (h : b*p^2=b*p) :
    b*p*(p-1)=0 := by
  calc
    _ = b*p^2-b*p := by grind only
    _ = _ := by rw [h]; grind only

end RKResearch.ERK10AdjacentOriginMultiplier
#print axioms RKResearch.ERK10AdjacentOriginMultiplier.secondClock
#print axioms RKResearch.ERK10AdjacentOriginMultiplier.singletonOrigin
