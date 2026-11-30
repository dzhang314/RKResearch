module

/-! Scalar cross identity for the actual common last-row feed. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierLastEleven
open Lean.Grind

theorem commonFeed {R : Type} [CommRing R] (a b d z x y : R)
    (hx : x=a*z) (hy : y=b*z) :
    (b*d)*x-(a*d)*y=0 := by
  rw [hx,hy]
  grind

end RKResearch.ERK11LowCarrierLastEleven
#print axioms RKResearch.ERK11LowCarrierLastEleven.commonFeed
