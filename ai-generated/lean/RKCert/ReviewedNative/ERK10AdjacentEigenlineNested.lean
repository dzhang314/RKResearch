module

public import Init

/-! Fraction-free elementary receipts from the old entrance and the
nested linear reverse front in the adjacent eigenline chart.
The actual tableaux, support ranks and Vandermonde arguments are separate. -/

@[expose] public section
namespace RKResearch.ERK10AdjacentEigenlineNested
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K]

/-- The same low-pure-error line at the first two middle rows would
force the square of the collision discriminator to vanish. -/
theorem entrance (t g h : K) (a : 2*g=t^2-h) (b : 3*g=t^3-h)
    (c : 4*g=t^4-h) : t^2*(t-1)^2=0 := by
  calc
    _ = (t^4-h)-2*(t^3-h)+(t^2-h) := by grind only
    _ = _ := by rw [←a, ←b, ←c]; grind only

/-- Elimination of a consecutive moment in the two actual
overlapping integration recurrences, with no division by v. -/
theorem compatible (k S z t v a b : K)
    (hi : (k+1-S)*b=(k+1)*t*a)
    (lo : (k*v-1)*b=(k+1)*v*z*a) :
    ((k*v-1)*t-(k+1-S)*v*z)*b=0 := by
  calc
    _ = t*((k*v-1)*b)-v*z*((k+1-S)*b) := by grind only
    _ = _ := by rw [hi,lo]; grind only

/-- A zero affine transfer coefficient at two different indices pays
for the slope; the field proof only then uses nonzero factors. -/
theorem coefficientSlope (i j S z t v : K) :
    ((j*v-1)*t-(j+1-S)*v*z)-((i*v-1)*t-(i+1-S)*v*z)
       =(j-i)*v*(t-z) := by grind only

/-- A zero two-site transfer leaves identical first two positive
normalized power outputs. Their determinant detects a repeated site. -/
theorem deadTwoSite (x y r s : K) (h : x*r=y*s)
    (h' : x^2*r=y^2*s) : x*r*(x-y)=0 := by
  calc
    _ = x^2*r-y*(x*r) := by grind only
    _ = _ := by rw [h,h']; grind only

end RKResearch.ERK10AdjacentEigenlineNested
#print axioms RKResearch.ERK10AdjacentEigenlineNested.entrance
#print axioms RKResearch.ERK10AdjacentEigenlineNested.compatible
#print axioms RKResearch.ERK10AdjacentEigenlineNested.coefficientSlope
#print axioms RKResearch.ERK10AdjacentEigenlineNested.deadTwoSite
