module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushMass
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Twelve scalar clock push coefficients from the paid next
mass rungs, at width three only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicP4NextRung : Fin 4→I38CubicTime 2 :=
  ![i38CubicP4PushRecorded 0 1,i38CubicP4PushRecorded 0 2,
    i38CubicP4PushRecorded 0 3,i38CubicP4MassNext]

theorem i38_cubic_p4_next_rung (i : Fin 4) :
    i38P4MassPush i38CubicP4Rear (i.val+1)=i38CubicP4NextRung i := by
  fin_cases i
  · exact i38_cubic_p4_mass_rungs 1
  · exact i38_cubic_p4_mass_rungs 2
  · exact i38_cubic_p4_mass_rungs 3
  · exact i38_cubic_p4_mass_fifth

theorem i38_cubic_p4_clock_push_checked (i : Fin 4) :
    push (historicalKernel i38CubicShortG .clock)
      (historicalForms i38CubicShortG i38CubicShortV 0 0 false) i=
      i38CubicP4PushRecorded 1 i := by
  rw [i38_cubic_p4_compact_rear,i38_p4_push_mass_ladder]
  change ((i.val+1:ℕ):I38CubicTime 2)*i38P4MassPush i38CubicP4Rear (i.val+1)=_
  rw [i38_cubic_p4_next_rung]
  apply Model.eq_fields
  intro j
  rw [i38_jet3_coeff_mul]
  fin_cases i <;> fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
