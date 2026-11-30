module

/-! Portable scalar factor for the actual left endpoint simplicity argument. -/@[expose] public section
namespace RKResearch.ERK11Dormant8EndpointArithmetic
open Lean.Grind

theorem affineMixedShift {R : Type} [CommRing R]
    (I₀ I₁ I₂ s z u v : R)
    (h : I₂-(s+z)*I₁+s*z*I₀ = 0) :
    u*(I₁-s*I₀)+v*(I₂-s*I₁) = (I₁-s*I₀)*(u+v*z) := by
  have hr : I₂-s*I₁ = z*(I₁-s*I₀) := by grind
  rw [hr]
  grind

theorem rankPlaceMark :
    ((20*5+19*(27+5) : Int) % 31) = 26 := by decide

end RKResearch.ERK11Dormant8EndpointArithmetic
#print axioms RKResearch.ERK11Dormant8EndpointArithmetic.affineMixedShift
#print axioms RKResearch.ERK11Dormant8EndpointArithmetic.rankPlaceMark
