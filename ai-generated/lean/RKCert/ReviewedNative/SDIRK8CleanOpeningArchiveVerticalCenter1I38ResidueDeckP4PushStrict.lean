module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushClock
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Nine scalar strict push coefficients, after both input
mass rungs have been paid. The last row is subtraction only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

private theorem i38_jet3_coeff_diff (p q : I38CubicTime 2) (j : Fin 3) :
    MonicCoefficientModel.coeff (p-q) j=
      MonicCoefficientModel.coeff p j-MonicCoefficientModel.coeff q j := by
  change MonicCoefficientModel.coeff (minus p q) j=_
  simp only [minus,plus,neg,MonicCoefficientModel.scale,coeff_ofCoeffs,neg_one_mul,sub_eq_add_neg]

theorem i38_cubic_p4_strict_push_checked (i : Fin 4) :
    push (historicalKernel i38CubicShortG .strict)
      (historicalForms i38CubicShortG i38CubicShortV 0 0 false) i=
      i38CubicP4PushRecorded 2 i := by
  rw [i38_cubic_p4_compact_rear,i38_p4_push_mass_ladder]
  change i38P4MassPush i38CubicP4Rear (i.val+1)-i38CubicShortG*i38P4MassPush i38CubicP4Rear i.val=_
  rw [i38_cubic_p4_next_rung,i38_cubic_p4_mass_rungs]
  fin_cases i
  · apply Model.eq_fields
    intro j
    rw [i38_jet3_coeff_diff,i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · apply Model.eq_fields
    intro j
    rw [i38_jet3_coeff_diff,i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · apply Model.eq_fields
    intro j
    rw [i38_jet3_coeff_diff,i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · change i38CubicP4PushRecorded 2 3+i38CubicShortG*i38CubicP4PushRecorded 0 3-
      i38CubicShortG*i38CubicP4PushRecorded 0 3=i38CubicP4PushRecorded 2 3
    exact add_sub_cancel_right _ _

theorem i38_cubic_p4_push_checked (s : Fin 3) :
    push (historicalKernel i38CubicShortG (i38DeckMomentKind s))
      (historicalForms i38CubicShortG i38CubicShortV 0 0 false)=i38CubicP4PushRecorded s := by
  funext i
  fin_cases s
  · rw [i38_cubic_p4_compact_rear]
    change push (historicalKernel i38CubicShortG .mass) i38CubicP4Rear i=_
    rw [i38_p4_push_mass_ladder]
    exact i38_cubic_p4_mass_rungs i
  · exact i38_cubic_p4_clock_push_checked i
  · exact i38_cubic_p4_strict_push_checked i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
