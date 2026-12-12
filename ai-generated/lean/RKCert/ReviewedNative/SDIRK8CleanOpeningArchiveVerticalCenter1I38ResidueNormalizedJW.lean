module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedWW
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only normalized column 2, from its three literals. No
moment formula, cofactor, or gate is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_normalized_jw_checked :
    i38CubicNormalizedFromBank 2=i38CubicNormalizedData 2 := by
  apply i38_residue_col_ext
  all_goals
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
