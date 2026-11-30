module

/-! Cleared determinant of the two genuine primitive readings in DIRK11. -/@[expose] public section
namespace RKResearch.DIRK11TwoWeightedPrimitiveDeterminant
open Lean.Grind

theorem cleared_det {R : Type} [CommRing R] (u v : R) :
    (u^3*(2*v-u))*(v^4*(5*u-3*v)) -
      (v^3*(2*u-v))*(u^4*(5*v-3*u)) =
      6*u^3*v^3*(u-v)^3 := by
  grind

end RKResearch.DIRK11TwoWeightedPrimitiveDeterminant
#print axioms RKResearch.DIRK11TwoWeightedPrimitiveDeterminant.cleared_det
