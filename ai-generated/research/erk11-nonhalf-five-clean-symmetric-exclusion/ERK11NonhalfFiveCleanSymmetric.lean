module

/-! Denominator-free scalar gates used by the symmetric exclusion. -/@[expose] public section
namespace RKResearch.ERK11NonhalfFiveCleanSymmetric
open Lean.Grind

theorem reflectionFactor {R : Type} [CommRing R] (theta x : R) :
    (theta+1)*x-theta-x^2=(x-theta)*(1-x) := by grind

theorem quadraticTwoRootNorm {R : Type} [CommRing R] (z p a b : R)
    (hq : p^2-p+z=0) (hl : a+b*p=0) :
    a*(a+b)+z*b^2=0 := by
  have ha : a= -b*p := by grind
  rw [ha]
  calc
    _ = b^2*(p^2-p+z) := by grind
    _ = 0 := by rw [hq]; grind

end RKResearch.ERK11NonhalfFiveCleanSymmetric
#print axioms RKResearch.ERK11NonhalfFiveCleanSymmetric.reflectionFactor
#print axioms RKResearch.ERK11NonhalfFiveCleanSymmetric.quadraticTwoRootNorm
