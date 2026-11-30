module

/-! The actual two reciprocal temporal pairings on the shared clock. -/@[expose] public section
namespace RKResearch.ERK11Dormant8RightInitialArithmetic
open Lean.Grind

theorem sameClockAltRow {R : Type} [CommRing R]
    (s D f F h A B u v C P Q Xl : R)
    (h₁ : F*u*h+s*A*C = 0)
    (h₂ : s*D*(f-F)+F*f*v*h+s*f*B*C = 0)
    (hp : P*F = Q)
    (hx : P*(f-F) = -h*Xl) :
    h*(f*Q*(A*v-u*B)-s*D*A*Xl) = 0 := by
  calc
    _ = P*(A*(s*D*(f-F)+F*f*v*h+s*f*B*C) -
        f*B*(F*u*h+s*A*C)) := by
      have hq : P*(F*(f*h*(A*v-u*B))) = Q*(f*h*(A*v-u*B)) := by
        rw [← hp]
        grind
      have hz : P*((f-F)*(s*D*A)) = (-h*Xl)*(s*D*A) := by
        rw [← hx]
        grind
      calc
        _ = Q*(f*h*(A*v-u*B)) + (-h*Xl)*(s*D*A) := by grind
        _ = P*(F*(f*h*(A*v-u*B))) + P*((f-F)*(s*D*A)) := by rw [hq, hz]
        _ = _ := by grind
    _ = 0 := by rw [h₁,h₂]; grind

theorem alternateResidue :
    ((45 : Int) % 61) ≠ 0 := by decide

end RKResearch.ERK11Dormant8RightInitialArithmetic
#print axioms RKResearch.ERK11Dormant8RightInitialArithmetic.sameClockAltRow
#print axioms RKResearch.ERK11Dormant8RightInitialArithmetic.alternateResidue
