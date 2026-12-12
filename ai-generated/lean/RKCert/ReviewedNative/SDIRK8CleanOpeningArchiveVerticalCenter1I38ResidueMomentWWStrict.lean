module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only the strict kernel of normalized projection 3. Each
of its four cells is checked in five separate small slots. The
already-checked ff coefficient 4 is reused. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_moment_band_ww_strict (rear front : Bool) (j : Fin 5) :
    i38CubicWeightedMoment 3 .strict rear front j.val=
      i38CubicMomentTableSlot 3 .strict rear front j.val := by
  cases rear <;> cases front
  · fin_cases j
    · decide
    · decide
    · decide
    · decide
    · exact i38_cubic_weighted_moment_ww_strict_ff_four
  · fin_cases j <;> decide
  · fin_cases j <;> decide
  · fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
