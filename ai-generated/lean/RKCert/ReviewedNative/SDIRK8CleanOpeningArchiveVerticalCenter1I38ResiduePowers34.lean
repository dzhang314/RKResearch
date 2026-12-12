module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueTimePilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The next two powers are locked against a literal predecessor
and the literal first power, with a separate decision per slot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_time_power_zero :
    (1:I38CubicTime 4)=i38CubicTimePower 0 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_time_power_one :
    i38CubicTimeDiagonal=i38CubicTimePower 1 := rfl

theorem i38_cubic_time_power_step3 :
    i38CubicTimePower 2*i38CubicTimeDiagonal=i38CubicTimePower 3 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_time_power_step4 :
    i38CubicTimePower 3*i38CubicTimeDiagonal=i38CubicTimePower 4 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
