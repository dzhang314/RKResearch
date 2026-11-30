module

/-! Scalar Jacobi projection ingredients for the nonhalf five-carrier chart. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierTwoEnded
open Lean.Grind

theorem crossOfCalibrated {R : Type} [CommRing R] (a b c d l : R)
    (h0 : b+l*a=0) (h1 : d+l*c=0) :
    b*c-a*d=0 := by
  have h2 : b= -l*a := by grind
  have h3 : d= -l*c := by grind
  rw [h2,h3]
  grind

theorem adjFirst {R : Type} [CommRing R] (a b c d x y : R) :
    d*(a*x+b*y)-b*(c*x+d*y)=(a*d-b*c)*x := by grind

theorem adjSecond {R : Type} [CommRing R] (a b c d x y : R) :
    a*(c*x+d*y)-c*(a*x+b*y)=(a*d-b*c)*y := by grind

theorem sameFunctionalCross {R : Type} [CommRing R] (a b x y : R) :
    (a*x)*(b*y)-(a*y)*(b*x)=0 := by grind

end RKResearch.ERK11LowCarrierTwoEnded
#print axioms RKResearch.ERK11LowCarrierTwoEnded.crossOfCalibrated
#print axioms RKResearch.ERK11LowCarrierTwoEnded.adjFirst
#print axioms RKResearch.ERK11LowCarrierTwoEnded.adjSecond
#print axioms RKResearch.ERK11LowCarrierTwoEnded.sameFunctionalCross
