module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4TableFalse
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4FrontTrue
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The true-front table checks only the nine scalar
convolutions against the already read stock pushes. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_p4_table_true_checked (s : Fin 3) :
    i38CubicP4TableStock s true=i38CubicP4TableRecorded s true := by
  rw [i38_cubic_p4_table_from_push,i38_cubic_p4_front_true_literal]
  apply Model.eq_fields
  intro j
  rw [i38_jet3_coeff_dot]
  fin_cases s <;> fin_cases j <;> decide

theorem i38_cubic_p4_table_checked (s : Fin 3) (b : Bool) :
    i38CubicP4TableStock s b=i38CubicP4TableRecorded s b := by
  cases b
  · exact i38_cubic_p4_table_false_checked s
  · exact i38_cubic_p4_table_true_checked s

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
