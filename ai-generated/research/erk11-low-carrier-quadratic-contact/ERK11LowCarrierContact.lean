module

/-! Cleared scalar factors for one-axis physical contact. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierContact
open Lean.Grind

theorem secondRootFactor {R : Type} [CommRing R]
    (q2 q1 a b x : R) (h : q2*(a+b)+q1=0) :
    -q1-q2*(a+x)=q2*(b-x) := by grind

theorem oneAxis {R : Type} [CommRing R] (a b r s m n c : R)
    (hm : (b-r)*m=c) (hn : (b-s)*n=c) :
    (a*(b-r))*m-(a*(b-s))*n=0 := by
  calc
    _ = a*((b-r)*m-(b-s)*n) := by grind
    _ = 0 := by rw [hm,hn]; grind

end RKResearch.ERK11LowCarrierContact
#print axioms RKResearch.ERK11LowCarrierContact.secondRootFactor
#print axioms RKResearch.ERK11LowCarrierContact.oneAxis
