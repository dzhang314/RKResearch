module

/-! Small cleared affine-root conditions in the guarded dormant-eight chart.
No inversion, root classification, or tableau-level conclusion is asserted here. -/@[expose] public section
namespace RKResearch.ERK11Dormant8OppositeEndpointAffineCore
open Lean.Grind

theorem rawEndpointAffine {R : Type} [CommRing R]
    (w s₀ s₁ q₀ qw xEnd : R)
    (hx : w*s₁*xEnd=w*s₁*q₀-(s₁*q₀+s₀*qw)) :
    w*s₁*xEnd=(w-1)*s₁*q₀-s₀*qw := by
  rw [hx]
  grind

theorem chordFromAffineZero {R : Type} [CommRing R]
    (w p₀ p₁ qMid qEnd xEnd hEnd y : R)
    (hFit : w*qEnd=(w-1)*(p₀+p₁)+w*xEnd*hEnd)
    (hAff : xEnd=0)
    (hMid : w^2*(2*p₀+w*p₁)=16*qMid) :
    w^2*(w-1)*(2-w)*(p₀+p₁*y) =
        w^3*qEnd*(2*y-w)+16*(w-1)*qMid*(1-y) := by
  have hEnd' : (w-1)*(p₀+p₁)=w*qEnd := by
    rw [hAff] at hFit
    grind
  calc
    _ = w^2*((w-1)*(p₀+p₁))*(2*y-w)+
              (w-1)*(w^2*(2*p₀+w*p₁))*(1-y) := by grind
    _ = _ := by rw [hEnd',hMid] <;> grind

theorem exactFactorDegrees :
    1*8+4*2+4*2+8*42+12*6+752=(1184:Nat) ∧
    4*2+4*2+8+8*42+12*5+36+728=(1184:Nat) ∧
    8*68+80*8=(1184:Nat) := by decide

theorem leftOrdinaryWitness :
    ((23*13-17 : Int)%31)=3 ∧ ((23*13-20 : Int)%31)=0 ∧
    ((13*20-13*17 : Int)%31)=8 := by decide

theorem rightOrdinaryWitness :
    ((5*15-19 : Int)%31)=25 ∧ ((5*24-9 : Int)%31)=18 ∧
    ((15*9-24*19 : Int)%31)=20 := by decide

end RKResearch.ERK11Dormant8OppositeEndpointAffineCore
#print axioms RKResearch.ERK11Dormant8OppositeEndpointAffineCore.rawEndpointAffine
#print axioms RKResearch.ERK11Dormant8OppositeEndpointAffineCore.chordFromAffineZero
#print axioms RKResearch.ERK11Dormant8OppositeEndpointAffineCore.exactFactorDegrees
#print axioms RKResearch.ERK11Dormant8OppositeEndpointAffineCore.leftOrdinaryWitness
#print axioms RKResearch.ERK11Dormant8OppositeEndpointAffineCore.rightOrdinaryWitness
