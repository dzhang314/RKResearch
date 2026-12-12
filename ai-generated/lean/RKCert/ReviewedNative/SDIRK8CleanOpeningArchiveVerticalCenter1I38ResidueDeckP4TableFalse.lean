module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushStrict
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4FrontFalse
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Nine width-three independently checked false-front
table slots, after the rear push has already been paid. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0 ArchiveQ0.ExteriorPencil MonicCoefficientModel SmallProjectiveCubicCut

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicP4TableStock (s : Fin 3) (b : Bool) : I38CubicTime 2 :=
  historicalTable i38CubicShortG (559:I38CubicTime 2) i38CubicShortV (i38DeckMomentKind s)
    ⟨i38CubicDeckQ 1,i38CubicDeckQ 0⟩ ⟨0,i38CubicDeckQ 0⟩ false b

noncomputable def i38CubicP4TableRecorded (s : Fin 3) (b : Bool) : I38CubicTime 2 :=
  i38CubicTimeData 2 ((i38ResidueP4Table.getD s.val []).getD (if b then 1 else 0) [])

theorem i38_cubic_p4_table_from_push (s : Fin 3) (b : Bool) :
    i38CubicP4TableStock s b=dotFour (i38CubicP4Front b) (i38CubicP4PushRecorded s) := by
  unfold i38CubicP4TableStock
  rw [i38_center_right_table_push,i38_cubic_p4_compact_front,i38_cubic_p4_push_checked]

theorem i38_cubic_p4_table_false_checked (s : Fin 3) :
    i38CubicP4TableStock s false=i38CubicP4TableRecorded s false := by
  rw [i38_cubic_p4_table_from_push,i38_cubic_p4_front_false_literal]
  apply Model.eq_fields
  intro j
  rw [i38_jet3_coeff_dot]
  fin_cases s <;> fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
