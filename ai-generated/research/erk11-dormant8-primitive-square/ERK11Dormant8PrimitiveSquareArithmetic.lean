module

/-! Exact scalar clearing for the actual row-nine read and square witnesses. -/@[expose] public section
namespace RKResearch.ERK11Dormant8PrimitiveSquareArithmetic
open Lean.Grind

theorem rowNineClearing {R : Type} [CommRing R]
    (s A u h F p₉ m inv : R)
    (hm : inv*m=1)
    (hpair : s*A*(inv*p₉)+F*u*h=0) :
    s*A*p₉=-(m*F*u*h) := by
  have hh : m*(s*A*(inv*p₉)+F*u*h)=0 := by rw [hpair]; grind
  have hi : m*inv=1 := by grind
  grind

theorem pairInverseNumerator {R : Type} [CommRing R]
    (b₁ b₂ f₁ f₂ p₁ p₂ : R) :
    (b₁*b₂*(f₂-f₁)^2)*(b₁*p₁^2+b₂*p₂^2) =
      (b₁*f₁^2+b₂*f₂^2)*(b₁*p₁+b₂*p₂)^2
      -2*(b₁*f₁+b₂*f₂)*(b₁*p₁+b₂*p₂)*(b₁*p₁*f₁+b₂*p₂*f₂)
      +(b₁+b₂)*(b₁*p₁*f₁+b₂*p₂*f₂)^2 := by
  grind

theorem actualSquareDifferences :
    ((12-32 : Int) % 37) = 17 ∧ ((24-3 : Int) % 29) = 21 ∧
    ((26-35 : Int) % 47) = 38 := by decide

theorem simplePairLifts :
    ((25*7-1*17 : Int) % 37) = 10 ∧
    ((20*24-22*2 : Int) % 29) = 1 := by decide

end RKResearch.ERK11Dormant8PrimitiveSquareArithmetic
#print axioms RKResearch.ERK11Dormant8PrimitiveSquareArithmetic.rowNineClearing
#print axioms RKResearch.ERK11Dormant8PrimitiveSquareArithmetic.pairInverseNumerator
#print axioms RKResearch.ERK11Dormant8PrimitiveSquareArithmetic.actualSquareDifferences
#print axioms RKResearch.ERK11Dormant8PrimitiveSquareArithmetic.simplePairLifts
