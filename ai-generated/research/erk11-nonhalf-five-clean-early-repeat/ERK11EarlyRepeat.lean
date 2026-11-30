module

/-! Scalar cores of the repeat before the third distinct clean label. -/@[expose] public section
namespace RKResearch.ERK11EarlyRepeat
open Lean.Grind

theorem doublePrimitive {R : Type} [CommRing R] (a b c r : R)
    (h₁ : 3*a*r^2+4*b*r+6*c=0)
    (h₂ : 12*a*r^2+15*b*r+20*c=0) :
    r*(6*a*r+5*b)=0 ∧ 2*(10*c-3*a*r^2)=0 := by grind

theorem thirdDistinctFactor {R : Type} [CommRing R] (z : R) :
    (5*z^4-8*z^3+3*z^2)-2*(2*z^5-3*z^4+z^3)
      = -z^2*(z-1)^2*(4*z-3) := by grind

theorem linearHullMinors {R : Type} [CommRing R] (a b c d u : R)
    (h₁ : b=u*a) (h₂ : c=u*b) (h₃ : d=u*c) :
    a*c-b^2=0 ∧ a*d-b*c=0 ∧ b*d-c^2=0 := by
  rw [h₃,h₂,h₁]
  grind

end RKResearch.ERK11EarlyRepeat
#print axioms RKResearch.ERK11EarlyRepeat.doublePrimitive
#print axioms RKResearch.ERK11EarlyRepeat.thirdDistinctFactor
#print axioms RKResearch.ERK11EarlyRepeat.linearHullMinors
