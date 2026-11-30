module

/-! Denominator-free scalar consequence of the compact left temporal rank-loss moments. -/@[expose] public section
namespace RKResearch.ERK11NeighborNonsharedLeftArithmetic
open Lean.Grind

theorem compactMomentMinor {R : Type} [CommRing R]
    (g e a0 a1 b0 b1 : R)
    (h0 : e*b0 = g*a0) (h1 : e*b1 = g*a1) :
    g*(a0*b1-a1*b0)=0 ∧ e*(a0*b1-a1*b0)=0 := by
  constructor
  · calc
      g*(a0*b1-a1*b0) = (g*a0)*b1-(g*a1)*b0 := by grind
      _ = 0 := by rw [← h0, ← h1]; grind
  · calc
      e*(a0*b1-a1*b0) = a0*(e*b1)-a1*(e*b0) := by grind
      _ = 0 := by rw [h0, h1]; grind

end RKResearch.ERK11NeighborNonsharedLeftArithmetic

#print axioms RKResearch.ERK11NeighborNonsharedLeftArithmetic.compactMomentMinor
