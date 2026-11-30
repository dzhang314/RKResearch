module

/-! Scalar gates for the genuine linear carrier profile. -/@[expose] public section
namespace RKResearch.ERK11FiveCleanLinear
open Lean.Grind

theorem actualTwoSiteMomentPivot {R : Type} [CommRing R] (a b u v : R) :
    (a+b)*(a*u^2+b*v^2)-(a*u+b*v)^2=a*b*(u-v)^2 := by grind

theorem clearedFirstResidual {R : Type} [CommRing R] (r s : R) :
    r*(12*s^3-12*r*s^2)-(9*s^4-8*r*s^3)
      = -s^2*(9*s^2-20*r*s+12*r^2) := by grind

theorem negativeSecondCompletion {R : Type} [CommRing R] (r s : R) :
    9*(9*s^2-20*r*s+12*r^2)=(9*s-10*r)^2+8*r^2 := by grind

end RKResearch.ERK11FiveCleanLinear
#print axioms RKResearch.ERK11FiveCleanLinear.actualTwoSiteMomentPivot
#print axioms RKResearch.ERK11FiveCleanLinear.clearedFirstResidual
#print axioms RKResearch.ERK11FiveCleanLinear.negativeSecondCompletion
