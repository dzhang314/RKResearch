module

/-! Cleared arithmetic used by the exact five-clean trace and sign packet. -/@[expose] public section
namespace RKResearch.ERK11NonhalfFiveCleanQuotient
open Lean.Grind

theorem originPrimitiveGate {R : Type} [CommRing R] (ar b : R)
    (h₁ : 2*ar+3*b=0) (h₂ : 3*ar+4*b=0) :
    ar=0 ∧ b=0 := by grind

theorem earlyTwoCarriers {R : Type} [CommRing R] (u v x y : R)
    (h₀ : u+v=0) (h₁ : x*u+y*v=0) :
    (x-y)*u=0 ∧ (x-y)*v=0 := by grind

theorem negativeCensus (physical virtual : Nat)
    (below : 1≤physical+virtual) (above : physical+virtual≤2) :
    (virtual=2 → physical=0) ∧ (physical=2 → virtual=0) ∧
    (physical=0 → 1≤virtual) := by omega

end RKResearch.ERK11NonhalfFiveCleanQuotient
#print axioms RKResearch.ERK11NonhalfFiveCleanQuotient.originPrimitiveGate
#print axioms RKResearch.ERK11NonhalfFiveCleanQuotient.earlyTwoCarriers
#print axioms RKResearch.ERK11NonhalfFiveCleanQuotient.negativeCensus
