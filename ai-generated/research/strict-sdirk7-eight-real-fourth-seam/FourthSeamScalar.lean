module
public import Init.Grind

@[expose] public section

namespace SDIRK7.FourthSeam
open Lean.Grind

/-- Two cleared monic seventh-degree products cancel in degree seven.
    The actual `hF`, `hR` are values of monic cubics, `p`, `q` of quadratics. -/
theorem cancelLeading {K : Type} [CommRing K] (X a b hF hR p q : K) :
    (X-b)*hR*(hF+p) - (X-a)*hF*(hR-q) =
      (a-b)*hF*hR+(X-b)*hR*p+(X-a)*hF*q := by
  grind

#print axioms cancelLeading
end SDIRK7.FourthSeam
end
