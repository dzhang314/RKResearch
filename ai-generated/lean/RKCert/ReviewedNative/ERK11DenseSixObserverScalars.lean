module

public import Init

/-! The fraction-free variance test for a singleton dense-six observer.
The tableau-to-moment reduction and stage chronology are separate. -/

@[expose] public section
namespace RKResearch.ERK11DenseSixObservers
open Lean.Grind

theorem singleFutureClock {K : Type} [CommRing K] (a y : K)
    (h1 : 2*y = 1+a) (h2 : 3*y^2 = 1+a+a^2) : (1-a)^2 = 0 := by
  calc
    _ = 4*(1+a+a^2)-3*(1+a)^2 := by grind only
    _ = 4*(3*y^2)-3*(2*y)^2 := by rw [←h2, ←h1]
    _ = _ := by grind only

#print axioms singleFutureClock
end RKResearch.ERK11DenseSixObservers
