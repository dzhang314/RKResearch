module

/-! A scalar rank-one Gram determinant and actual reverse-rank contrast checks. -/@[expose] public section
namespace RKResearch.ERK11Dormant8ReverseRankOneArithmetic
open Lean.Grind

theorem oneDimensionalGram {R : Type} [CommRing R]
    (h x y : R) :
    (h*x^2)*(h*y^2)=(h*x*y)^2 := by grind

theorem defectCleared {R : Type} [CommRing R]
    (s e invB b t : R) (hb : b*invB=1)
    (h : s*(invB-t)=e^2) :
    s*(1-b*t)=b*e^2 := by
  calc
    s*(1-b*t) = b*(s*(invB-t)) := by grind
    _ = b*e^2 := by rw [h]

theorem reverseRankContrasts :
    (((33-16)*23-1^2 : Int)%37)=20 ∧
    (((6-15)*11-19^2 : Int)%29)=4 ∧
    (((15-30)*46-24^2 : Int)%47)=3 := by decide

end RKResearch.ERK11Dormant8ReverseRankOneArithmetic
#print axioms RKResearch.ERK11Dormant8ReverseRankOneArithmetic.oneDimensionalGram
#print axioms RKResearch.ERK11Dormant8ReverseRankOneArithmetic.defectCleared
#print axioms RKResearch.ERK11Dormant8ReverseRankOneArithmetic.reverseRankContrasts
