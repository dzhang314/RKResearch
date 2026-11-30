module

/-! Cleared constant-affine chord algebra, separate from tableau ingress. -/@[expose] public section
namespace RKResearch.ERK11Dormant8ConstantAffineCore
open Lean.Grind

theorem quarticTopAtConstantAffine {R : Type} [CommRing R]
    (w p₁ q₄ x₁ h₃ : R)
    (hCoeff : w*q₄+p₁=w*x₁*h₃)
    (hConst : x₁=0) : p₁=-(w*q₄) := by
  rw [hConst] at hCoeff
  grind

theorem chordAtConstantAffine {R : Type} [CommRing R]
    (w p₀ p₁ q₄ qMid m x : R)
    (hTop : p₁=-(w*q₄))
    (hMid : w^2*(p₀+p₁*m)=8*qMid) :
    w^2*(p₀+p₁*x)=8*qMid-w^3*q₄*(x-m) := by
  calc
    _ = w^2*(p₀+p₁*m)+w^2*p₁*(x-m) := by grind
    _ = _ := by rw [hMid,hTop] <;> grind

theorem topCoefficientLiveAtConstantAffine {R : Type} [CommRing R]
    (w p₀ p₁ x₀ x₁ q₄ other : R)
    (hTop : p₁=-(w*q₄))
    (hConst : x₁=0)
    (hDet : (p₁*x₀-p₀*x₁)*other≠0) :
    q₄≠0 := by
  intro hz
  apply hDet
  rw [hTop,hConst,hz]
  grind

theorem rawFrozenFittedSlope {R : Type} [CommRing R]
    (m U W A B T : R) (hT : T=0) :
    (U*B-m*(T*A-W*B), T*A-W*B)=(B*(U+m*W), -(B*W)) := by
  rw [hT]
  congr <;> grind

theorem exactResultantDegrees :
    96+1150+4*2+4*2+11*2+11*3+57*5+12*6+8*105=(2514:Nat) ∧
    60+14+18+36+1071+4*2+12*2+12*2+15*2+4*3+57*5+12*10+8*105=(2542:Nat) ∧
    19*68+16*80=(2572:Nat) ∧ 18*68+17*80=(2584:Nat) := by decide

theorem leftReducedOrdinary :
    ((25*33-13 : Int)%43)=38 ∧ ((25*17-9 : Int)%43)=29 ∧
    ((33*9-17*13 : Int)%43)=33 := by decide

theorem rightReducedOrdinary :
    ((1*1-4 : Int)%43)=40 ∧ ((1*23-1 : Int)%43)=22 ∧
    ((1*1-23*4 : Int)%43)=38 := by decide

end RKResearch.ERK11Dormant8ConstantAffineCore
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.chordAtConstantAffine
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.topCoefficientLiveAtConstantAffine
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.rawFrozenFittedSlope
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.quarticTopAtConstantAffine
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.exactResultantDegrees
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.leftReducedOrdinary
#print axioms RKResearch.ERK11Dormant8ConstantAffineCore.rightReducedOrdinary
