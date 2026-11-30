module

public import Init

@[expose] public section
namespace RKResearch.ERK10ConfluentLinearCap
open Lean.Grind
variable {K : Type} [CommRing K]
/-- The first two power coordinates of J(c,0) must have ratio a. -/
theorem powerPivot (a c : K) : 2*c^3-3*a*c^2=c^2*(2*c-3*a) := by grind only
/-- First three input-coordinate determinant with two distinct amplitudes at a. -/
theorem pivotMinor (a c u v : K) :
    a*(0-v*c^2)-a^2*(0-v*c)+u*(a*c^2-a^2*c) =
    -(v-u)*a*c*(c-a) := by grind only
end RKResearch.ERK10ConfluentLinearCap
#print axioms RKResearch.ERK10ConfluentLinearCap.pivotMinor
