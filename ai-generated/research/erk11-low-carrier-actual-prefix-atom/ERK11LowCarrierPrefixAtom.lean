module

/-! Scalar cross for the two paid grade-six prefix primitives. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierPrefixAtom
open Lean.Grind

theorem commonLateEndpoint {R : Type} [CommRing R] (l1 l2 j1 j2 z : R)
    (a : l1+z*j1=0) (b : l2+z*j2=0) :
    l1*j2-l2*j1=0 := by
  have hl1 : l1= -z*j1 := by grind
  have hl2 : l2= -z*j2 := by grind
  rw [hl1,hl2]
  grind

theorem clearedCarrierCombination {R : Type} [CommRing R]
    (a b u v w : R) (h0 : u=a*w) (h1 : v=b*w) :
    b*u-a*v=0 := by
  rw [h0,h1]
  grind

end RKResearch.ERK11LowCarrierPrefixAtom
#print axioms RKResearch.ERK11LowCarrierPrefixAtom.commonLateEndpoint
#print axioms RKResearch.ERK11LowCarrierPrefixAtom.clearedCarrierCombination
