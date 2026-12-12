module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4TableTrue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueHeadTailRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushStrict

@[expose] public section

/-! Two signed width-three pair components at degree two
from the six paid table rows. The actual path map and
endgame determinant are separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_p4_pair_checked :
    let p:=historicalMiddlePair i38CubicShortG (559:I38CubicTime 2) i38CubicShortV (![i38CubicDeckQ 0,i38CubicDeckQ 1,0,0] : Fin 4→I38CubicTime 2) false
    MonicCoefficientModel.coeff p.x (2:Fin 3)=(i38CubicHeadDeck 4).x ∧
      MonicCoefficientModel.coeff p.z (2:Fin 3)=(i38CubicHeadDeck 4).z := by
  let F:=i38CubicP4TableStock
  let j:Fin 3:=2
  change MonicCoefficientModel.coeff (F 2 false*F 1 true-F 2 true*F 1 false) j=
    (i38CubicHeadDeck 4).x ∧
    MonicCoefficientModel.coeff (F 2 false*F 0 true-F 2 true*F 0 false) j=
    (i38CubicHeadDeck 4).z
  simp only [F,i38_cubic_p4_table_checked,i38_jet3_coeff_diff,i38_jet3_coeff_mul]
  constructor <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
