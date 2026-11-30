module

/-! Scalar and census cores of the both-repeated carrier exclusion.
The numerical tableau support and exact width arithmetic are separate. -/@[expose] public section
namespace RKResearch.ERK11BothRepeatedBoundaries
open Lean.Grind

theorem mixedShiftGap {R : Type} [CommRing R] (H x y C B J : R)
    (hx : H*x=C) (hy : H*y=B) (hJ : B-C=J) : H*(y-x)=J := by
  rw [← hJ,← hx,← hy]
  grind

theorem isolatedPairZero {R : Type} [CommRing R]
    (v w f g : R) (h₁ : v*f+w*g=0) (h₂ : v*f^2+w*g^2=0) :
    v*f*(f-g)=0 := by
  calc
    _ = (v*f^2+w*g^2)-g*(v*f+w*g) := by grind
    _ = _ := by rw [h₁,h₂]; grind

theorem quadraticHankelKernel {R : Type} [CommRing R]
    (a b c d e z w : R)
    (h₁ : a*z*w-b*(z+w)+c=0)
    (h₂ : b*z*w-c*(z+w)+d=0)
    (h₃ : c*z*w-d*(z+w)+e=0) :
    a*(c*e-d^2)-b*(b*e-c*d)+c*(b*d-c^2)=0 := by
  have hc : c=b*(z+w)-a*z*w := by grind
  have hd : d=c*(z+w)-b*z*w := by grind
  have he : e=d*(z+w)-c*z*w := by grind
  rw [he,hd,hc]
  grind

theorem matchingCensus (k m : Nat) (hk : k≤3) (_hk₀ : 1≤k) (hm : m≤2)
    (need : 6-2*k≤m) (support : 7≤(6-k)+2+(2-m)) :
    k=3 ∧ m=0 := by omega

theorem projectionDegrees :
    (6*9+6*9:Nat)=108 ∧ 6*13+6*12=150 ∧ 4+20=24 := by decide

end RKResearch.ERK11BothRepeatedBoundaries
#print axioms RKResearch.ERK11BothRepeatedBoundaries.mixedShiftGap
#print axioms RKResearch.ERK11BothRepeatedBoundaries.isolatedPairZero
#print axioms RKResearch.ERK11BothRepeatedBoundaries.quadraticHankelKernel
#print axioms RKResearch.ERK11BothRepeatedBoundaries.matchingCensus
#print axioms RKResearch.ERK11BothRepeatedBoundaries.projectionDegrees
