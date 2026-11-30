module

/-! Unit-safe cancellation of the known shared active (Q) read. -/@[expose] public section
namespace RKResearch.ERK11Dormant8RightEndpointFiniteArithmetic
open Lean.Grind

theorem cancelKnownRead {R : Type} [CommRing R]
    (q u L s d A D B : R) (hu : u*q=1)
    (hD : D=A*(s-d)*q) (h : q*L-s*D*B=0) :
    L-s*(s-d)*A*B=0 := by
  have hq : q*(L-s*(s-d)*A*B)=0 := by
    calc
      _ = q*L-s*D*B := by rw [hD]; grind
      _ = _ := h
  calc
    L-s*(s-d)*A*B = (u*q)*(L-s*(s-d)*A*B) := by rw [hu]; grind
    _ = u*(q*(L-s*(s-d)*A*B)) := by grind
    _ = _ := by rw [hq]; grind

end RKResearch.ERK11Dormant8RightEndpointFiniteArithmetic
#print axioms RKResearch.ERK11Dormant8RightEndpointFiniteArithmetic.cancelKnownRead
