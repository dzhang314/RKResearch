module

/-! Denominator-cleared scalar cores for the literal ERK11 prefix atom. -/@[expose] public section
namespace RKResearch.ERK11LinearFiveCleanPrefixAtom
open Lean.Grind

theorem bothAtomCoefficients {R : Type} [CommRing R]
    (a b x y z w : R)
    (h1 : a*x+b*y=0) (h2 : a*z+b*w=0) :
    a*(x*w-y*z)=0 ∧ b*(x*w-y*z)=0 := by
  constructor
  · calc
      a*(x*w-y*z) = (a*x+b*y)*w-(a*z+b*w)*y := by grind
      _ = 0 := by rw [h1,h2]; grind
  · calc
      b*(x*w-y*z) = (a*z+b*w)*x-(a*x+b*y)*z := by grind
      _ = 0 := by rw [h1,h2]; grind

theorem clearedCleanClock {R : Type} [CommRing R] (w y : R) :
    w^3*(6*w^2-15*y*w+10*y^2)*y^4 -
      w^2*(9*w^2-20*y*w+12*y^2)*y^5 =
      6*w^2*y^4*(w-y)^2*(w-2*y) := by grind

theorem companionCoefficientIdentity {R : Type} [CommRing R]
    (c0 c1 c2 d0 d1 d2 s : R) :
    c2*(d0+d1*s+d2*s^2) =
      d2*(c0+c1*s+c2*s^2) + (d0*c2-c0*d2) + s*(d1*c2-c1*d2) := by grind

end RKResearch.ERK11LinearFiveCleanPrefixAtom
#print axioms RKResearch.ERK11LinearFiveCleanPrefixAtom.bothAtomCoefficients
#print axioms RKResearch.ERK11LinearFiveCleanPrefixAtom.clearedCleanClock
#print axioms RKResearch.ERK11LinearFiveCleanPrefixAtom.companionCoefficientIdentity
