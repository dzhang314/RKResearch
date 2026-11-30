module

/-! Scalar fraction-free identities for the literal grade-six prefix cut. -/@[expose] public section
namespace RKResearch.ERK11EleventhEndpointLaw
open Lean.Grind

theorem crossedBackwardPrimitives {R : Type} [CommRing R] (t w y : R) :
    w^3*(6*w^2-15*y*w+10*y^2)*y^4 -
      w^2*(3*(2*t-1)*w^2-4*(3*t-1)*y*w+6*t*y^2)*y^5 =
      6*w^2*y^4*(w-y)^2*(w-t*y) := by grind

theorem tiedModeWeight {R : Type} [CommRing R] (t y : R) :
    y*((t*y)*(t*y-y)*(t*y-(2*t-1)*(t*y))) =
      -2*((t*y)^2*(t*y-y)^2) := by grind

theorem samePrefixClockProduct {R : Type} [CommRing R] (a p q b : R)
    (hp : a-p*b=0) (hq : a-q*b=0) :
    (p-q)*b=0 := by
  calc
    (p-q)*b = (a-q*b)-(a-p*b) := by grind
    _ = 0 := by rw [hq,hp]; grind

end RKResearch.ERK11EleventhEndpointLaw
#print axioms RKResearch.ERK11EleventhEndpointLaw.crossedBackwardPrimitives
#print axioms RKResearch.ERK11EleventhEndpointLaw.tiedModeWeight
#print axioms RKResearch.ERK11EleventhEndpointLaw.samePrefixClockProduct
