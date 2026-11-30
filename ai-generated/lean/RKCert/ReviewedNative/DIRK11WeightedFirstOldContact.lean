module

/-! Denominator-cleared old weighted-first primitive used in the exact alias projection. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstOldContact
open Lean.Grind
variable {R : Type} [CommRing R]

theorem true_old_primitive_scale (x p ell mu : R) :
    3*(p+6)*x^3+4*p*(p+6)*x^2+6*p^2*x
      -12*(ell*x-mu)*((p+6)*x^2+p*(p+6)*x+p^2) =
    3*(p+6)*(1-4*ell)*x^3
      +(4*(p+6)*(1-3*ell)*p+12*(p+6)*mu)*x^2
      +(6*(1-2*ell)*p^2+12*(p+6)*mu*p)*x+12*mu*p^2 := by
  grind

end RKResearch.DIRK11WeightedFirstOldContact
#print axioms RKResearch.DIRK11WeightedFirstOldContact.true_old_primitive_scale
