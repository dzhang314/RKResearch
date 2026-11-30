module

/-! Scalar gates for the first-ten width calibration and the paid square. -/@[expose] public section
namespace RKResearch.ERK11QuadraticConsecutiveSlope
open Lean.Grind

theorem tenthCutWeight {R : Type} [CommRing R] (Y y t : R) :
    2*Y^2*(Y-y)^2+y*Y*(Y-y)*(t*y-(2*t-1)*Y) =
      Y*(Y-y)*(Y-t*y)*(2*Y-y) := by grind

theorem slopeNorm {R : Type} [CommRing R] (D S T a b s : R)
    (hs : D*s^2-S*s+T=0) (ha : b=a*s) : D*b^2-S*b*a+T*a^2=0 := by
  rw [ha]
  calc
    D*(a*s)^2-S*(a*s)*a+T*a^2 = a^2*(D*s^2-S*s+T) := by grind
    _ = 0 := by rw [hs]; grind

theorem threeCoordinateCofactors {R : Type} [CommRing R]
    (a b c d e f x y : R) :
    x^2*(a*c-e^2)+2*x*y*(d*e-a*f)+y^2*(a*b-d^2) =
       a*(c*x^2-2*f*x*y+b*y^2)-(e*x-d*y)^2 := by grind

end RKResearch.ERK11QuadraticConsecutiveSlope
#print axioms RKResearch.ERK11QuadraticConsecutiveSlope.tenthCutWeight
#print axioms RKResearch.ERK11QuadraticConsecutiveSlope.slopeNorm
#print axioms RKResearch.ERK11QuadraticConsecutiveSlope.threeCoordinateCofactors
