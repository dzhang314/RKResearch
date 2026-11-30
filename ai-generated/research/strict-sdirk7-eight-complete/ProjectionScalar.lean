module
public import Init.Grind

@[expose] public section

namespace SDIRK7.CompleteProjection
open Lean.Grind

/-- The elementary symmetric recurrence through the cubic causal degree. -/
theorem symmetricCubic {K : Type} [CommRing K] (u v : K) :
    u^3+v^3=(u+v)*((u+v)^2-2*(u*v))-(u*v)*(u+v) := by
  grind

/-- The quadratic recovered over the finite spectral algebra has exactly
    the two chronological spacing modes, with no division by their gap. -/
theorem spacingQuadratic {K : Type} [CommRing K] (u v T : K) :
    T^2-(u+v)*T+u*v=(T-u)*(T-v) := by
  grind

#print axioms symmetricCubic
#print axioms spacingQuadratic
end SDIRK7.CompleteProjection
end
