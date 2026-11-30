module

/-! Cleared scalar coefficients of the physical DIRK11 weight subtraction. -/@[expose] public section
namespace RKResearch.DIRK11OneWeightedMask
open Lean.Grind
variable {R : Type} [CommRing R]

theorem corrected_quadratic (l x : R) (h : l*x^3=6) :
    6-3*l*x^3+2*l*x^3=0 := by
  calc
    6-3*l*x^3+2*l*x^3 = 6-l*x^3 := by grind
    _ = 0 := by rw [h]; grind

theorem corrected_cubic (l x : R) (h : l*x^3=6) :
    6*x-2*l*x^4+l*x^4=0 := by
  calc
    6*x-2*l*x^4+l*x^4 = x*(6-l*x^3) := by grind
    _ = 0 := by rw [h]; grind

theorem cleared_local_product (a d g h v : R) (he : d*h = g^2-a*g) :
    d*(v*g*h) = v*g^3-a*(v*g^2) := by
  calc
    d*(v*g*h) = (v*g)*(d*h) := by grind
    _ = v*g^3-a*(v*g^2) := by rw [he]; grind

end RKResearch.DIRK11OneWeightedMask
#print axioms RKResearch.DIRK11OneWeightedMask.corrected_quadratic
#print axioms RKResearch.DIRK11OneWeightedMask.corrected_cubic
#print axioms RKResearch.DIRK11OneWeightedMask.cleared_local_product
