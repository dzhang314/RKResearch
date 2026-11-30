module

/-! Portable arithmetic for a single repeated boundary in the three-carrier chart.
The mathematical bridge uses actual mixed flags, not ordinary reverse order eleven. -/@[expose] public section
namespace RKResearch.ERK11RepeatedBoundaryCarrier
open Lean.Grind

theorem repeatClock {R : Type} [CommRing R] (K C J z H c : R)
    (h : K*(C-z*H-J)+c=0) :
    (K*H)*z=K*(C-J)+c := by grind

theorem twoSiteClearing {R : Type} [CommRing R]
    (H x y C B I₀ I₁ I₂ : R)
    (hC : H*x=C) (hB : H*y=B) (hM : I₂-(x+y)*I₁+x*y*I₀=0) :
    H^2*I₂-H*(B+C)*I₁+B*C*I₀=0 := by
  rw [← hC,← hB]
  calc
    _ = H^2*(I₂-(x+y)*I₁+x*y*I₀) := by grind
    _ = _ := by rw [hM]; grind

theorem calibratedPairDet {R : Type} [CommRing R] (v w f g : R) :
    (v*f+w*g)*(v*f^3+w*g^3)-(v*f^2+w*g^2)^2=v*w*f*g*(f-g)^2 := by grind

theorem ordinarySelector {R : Type} [CommRing R]
    (x f w d J gam : R) (hJ : J=x*(x-1)*w*d) (hγ : d*w*f=gam) :
    f*J=gam*x*(x-1) := by
  rw [hJ,← hγ]
  grind

/-- The exact resultant/field ledger counts the original leading-loss factors. -/
theorem projectionDegrees :
    (192+4*21+4*42+24*9+189 : Nat)=849 ∧
    204+4*15+4*30+24*9+120+189=909 ∧ 192+4*15+4*30+24*9+189=777 ∧
    23*21+21*22=945 ∧ 23*21+24*22=1011 := by decide

theorem actualCubicMismatch : ((17-3 : Int)%29)=14 := by decide

theorem threeSelectors :
    ((0*(24*22-21*14)-23*(9*22-21*5)+17*(9*14-24*5):Int)%29)=22 ∧
    ((0*6+23*24+17*19:Int)%29)=5 ∧
    ((9*6+24*24+21*19:Int)%29)=14 ∧
    ((5*6+14*24+22*19:Int)%29)=1 ∧ ((4*8-19*5*(5-1):Int)%29)=0 := by decide

theorem exactMonicRemainder :
    ((24-6:Int)%29)=18 ∧ ((14-26:Int)%29)=17 ∧
    ((10-17:Int)%29)=22 ∧ ((17-9:Int)%29)=8 ∧
    ((24*12+20:Int)%29)=18 ∧ ((24*8-6*12+13:Int)%29)=17 ∧
    ((12-6*8:Int)%29)=22 ∧ ((8:Int)%29)=8 ∧ (20:Int)%29≠0 := by decide

end RKResearch.ERK11RepeatedBoundaryCarrier
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.repeatClock
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.twoSiteClearing
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.calibratedPairDet
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.ordinarySelector
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.projectionDegrees
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.actualCubicMismatch
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.threeSelectors
#print axioms RKResearch.ERK11RepeatedBoundaryCarrier.exactMonicRemainder
