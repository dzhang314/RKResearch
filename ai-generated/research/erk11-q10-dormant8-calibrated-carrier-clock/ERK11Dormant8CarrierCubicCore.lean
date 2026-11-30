module

/-! Cleared algebra for the other calibrated cubic root at the carrier clock.
These scalar ring identities do not assert the tableau-to-width transfer. -/@[expose] public section
namespace RKResearch.ERK11Dormant8CarrierCubicCore
open Lean.Grind

theorem halfQuadraticFactor {R : Type} [CommRing R]
    (w s₀ s₁ t x : R)
    (h : (2*w-1)*t=2*((2*w-1)*s₀+s₁)) :
    2*(w*s₀-(s₀-s₁)*x+t*x*(x-w))=(2*x-1)*(t*x-2*w*s₀) := by
  calc
    _ = (2*x-1)*(t*x-2*w*s₀)+x*(2*((2*w-1)*s₀+s₁)-(2*w-1)*t) := by grind
    _ = _ := by rw [h] <;> grind

theorem carrierClockChord {R : Type} [CommRing R]
    (w h p₀ p₁ qMid qHalf x : R)
    (h₁ : 2*h=1)
    (hMid : w^2*(p₀+p₁*w*h)=8*qMid)
    (hHalf : (2*w-1)*(p₀+p₁*h)=8*w*qHalf) :
    w^2*(2*w-1)*(1-w)*(p₀+p₁*x)=
      8*w^3*qHalf*(2*x-w)+8*(2*w-1)*qMid*(1-2*x) := by
  calc
    _ = (2*w-1)*(w^2*(p₀+p₁*w*h))*(1-2*x)+
        w^2*((2*w-1)*(p₀+p₁*h))*(2*x-w)-
        (2*h-1)*w^2*(2*w-1)*(1-w)*p₁*x := by grind
    _ = _ := by rw [h₁,hMid,hHalf] <;> grind

theorem exactLeftDegree :
    223+1644+2*11+2*11+3*12+3*12+3*15+9+10*57+12*12+168*8=(4095:Nat) ∧
    32*68+25*80=(4176:Nat) := by decide

theorem leftReducedOrdinary :
    ((22*8-73 : Int)%83)=20 ∧ ((22*73-37 : Int)%83)=75 ∧
    ((8*37-73*73 : Int)%83)=30 := by decide

theorem exactRightDegree :
    168+2+3+4*2+8*168+9+11+11*4+12*2+12*2+12*10+15+15*2+18+36+57*10+1548=
       (3974:Nat) ∧
    29*68+26*80=(4052:Nat) := by decide

theorem rightReducedOrdinary :
    ((36*28-29 : Int)%41)=36 ∧ ((36*22-31 : Int)%41)=23 ∧
    ((28*31-22*29 : Int)%41)=25 := by decide

end RKResearch.ERK11Dormant8CarrierCubicCore
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.halfQuadraticFactor
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.carrierClockChord
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.exactLeftDegree
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.leftReducedOrdinary
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.exactRightDegree
#print axioms RKResearch.ERK11Dormant8CarrierCubicCore.rightReducedOrdinary
