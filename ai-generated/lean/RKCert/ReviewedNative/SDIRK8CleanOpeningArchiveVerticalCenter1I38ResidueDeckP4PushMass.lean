module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4RearRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Finish the four recorded mass rungs without repeating
the paid pilot cell, then check the sole new rung as
strict3 + G*mass3. No division or tower evaluation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_p4_mass_rungs (i : Fin 4) :
    i38P4MassPush i38CubicP4Rear i.val=i38CubicP4PushRecorded 0 i := by
  apply Model.eq_fields
  intro j
  rw [i38_cubic_p4_rear_literal,i38_jet3_coeff_p4_mass]
  fin_cases i
  · fin_cases j
    · decide
    · decide
    · have h:=i38_cubic_p4_push_mass0_coeff2
      rw [i38_cubic_p4_compact_rear,i38_p4_push_mass_ladder] at h
      change MonicCoefficientModel.coeff (i38P4MassPush i38CubicP4Rear 0) (2:Fin 3)=_ at h
      rw [i38_cubic_p4_rear_literal,i38_jet3_coeff_p4_mass] at h
      exact h
  · fin_cases j <;> decide
  · fin_cases j <;> decide
  · fin_cases j <;> decide

noncomputable def i38CubicP4MassNext : I38CubicTime 2 :=
  i38CubicP4PushRecorded 2 3+i38CubicShortG*i38CubicP4PushRecorded 0 3

theorem i38_cubic_p4_mass_fifth :
    i38P4MassPush i38CubicP4Rear 4=i38CubicP4MassNext := by
  apply Model.eq_fields
  intro j
  rw [i38_cubic_p4_rear_literal,i38_jet3_coeff_p4_mass]
  simp only [i38CubicP4MassNext,i38_jet3_coeff_add,i38_jet3_coeff_mul]
  fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
