module

/-! Cleared scalar read for the leading-coefficient / point-residue pair. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierLinear
open Lean.Grind

theorem clearedEarliest {R : Type} [CommRing R] (y r : R)
    (h : 4*(-3*y)*r+6*(3*y-2*y^2)=0) :
    6*y*(3-2*r-2*y)=0 := by grind

theorem linearResidueAdjugate {R : Type} [CommRing R]
    (a b x y : R) :
    b*(x+a*y)-a*(x+b*y)=(b-a)*x ∧
    (x+b*y)-(x+a*y)=(b-a)*y := by grind

theorem commonAxis {R : Type} [CommRing R] (a b x y : R) :
    (a*x)*(b*y)-(a*y)*(b*x)=0 := by grind

end RKResearch.ERK11LowCarrierLinear
#print axioms RKResearch.ERK11LowCarrierLinear.clearedEarliest
#print axioms RKResearch.ERK11LowCarrierLinear.linearResidueAdjugate
#print axioms RKResearch.ERK11LowCarrierLinear.commonAxis
