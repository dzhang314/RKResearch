module
public import ERK12NativeCenteredCardinalFourthUnit
public import ERK12NativeCenteredCardinalFourthMinors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open scoped Matrix
variable {R : Type*} [CommRing R]


/-- Exact coefficient determinant reduction at the two
independent centered root relations. -/
theorem center_fourth_det_reduction (s t : R) :
    (centerFourthMatrix s t).det=centerFourthReductionH s t*centerFourthFactor t s+
      centerFourthReductionD s t*centerFourthD t+4500*centerFourthReducedDet s t := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,center_fourth_minor_0,center_fourth_minor_1,
    center_fourth_minor_2,center_fourth_minor_3]
  change
    (-1:R)^0*(990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 990*t^3 - 330*t^2      - 735*t + 201)*centerFourthMinor0Value s t +
    (-1:R)^1*(-396*t^4 + 360*t^2 - 60)*centerFourthMinor1Value s t +
    (-1:R)^2*(660*t^4 - 330*t^3 - 435*t^2 + 201*t      + 16)*centerFourthMinor2Value s t +
    (-1:R)^3*(-66*t^5 + 264*t^4 + 60*t^3 - 240*t^2      - 10*t + 40)*centerFourthMinor3Value s t = _
  simp only [centerFourthMinor0Value,centerFourthMinor1Value,centerFourthMinor2Value,
    centerFourthMinor3Value,centerFourthReductionH,centerFourthReductionD,centerFourthFactor,
    centerFourthD,centerFourthReducedDet]
  ring


theorem center_fourth_det_ne_zero {K : Type*} [Field K] [CharZero K] {s t : K}
    (h : centerFourthFactor t s=0) (d : centerFourthD t=0) :
    (centerFourthMatrix s t).det≠0 := by
  have u := center_fourth_det_integer_unit s t
  have r := center_fourth_det_reduction s t
  rw [h,d,mul_zero,mul_zero,sub_zero,sub_zero] at u
  rw [h,d,mul_zero,mul_zero,zero_add,zero_add] at r
  rw [r]
  apply mul_ne_zero (by norm_num)
  intro q
  rw [q,zero_mul] at u
  exact (by norm_num : (70606684463710163593216:K)≠0) u.symm

#print axioms center_fourth_det_reduction
#print axioms center_fourth_det_ne_zero

end RKResearch.Certified.Graded.ERK12.CardinalPair
end
