module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueStrippedQRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only seven scalar reads in the already checked cubic.
The front nontrivial window uses one, two, and three short
products. The rear read is one signed coefficient, not a
five-slot cofactor or triangular undo evaluation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel ArchiveQ0

local instance : Fact (1<1031) := ⟨by decide⟩

def i38CubicQGSlot (j : ℕ) : I38ResidueCubic :=
  i38CubicPack (i38ResidueReplayG.getD j i38CubicDataZero)

def i38CubicQRSlot (i : Fin 4) (j : ℕ) : I38ResidueCubic :=
  i38CubicPack ((i38ResidueReplayR.getD i.val []).getD j i38CubicDataZero)

noncomputable def i38CubicDeckQ (i : Fin 4) : I38CubicTime 2 :=
  i38CubicTimeData 2 (i38ResidueReplayQ.getD i.val [])

noncomputable def i38CubicQFrontLinear (k : ℕ) : I38ResidueCubic :=
  176*i38CubicQRSlot 1 (k+2)+475*i38CubicQRSlot 0 (k+2)

noncomputable def i38CubicQ1Short : Fin 3→I38ResidueCubic :=
  ![i38CubicQGSlot 0*i38CubicQFrontLinear 0,
    i38CubicQGSlot 0*i38CubicQFrontLinear 1+i38CubicQGSlot 1*i38CubicQFrontLinear 0,
    i38CubicQGSlot 0*i38CubicQFrontLinear 2+i38CubicQGSlot 1*i38CubicQFrontLinear 1+
      i38CubicQGSlot 2*i38CubicQFrontLinear 0]

noncomputable def i38CubicQ2Short : I38ResidueCubic :=
  i38CubicQGSlot 0*(-(i38CubicD^2)^2*i38CubicQRSlot 2 0+2*i38CubicQRSlot 0 2)

theorem i38_cubic_q_short_front_multipliers :
    rearGuard (559:I38ResidueCubic)=176 ∧ (3-(559:I38ResidueCubic))=475 := by
  constructor <;> decide

theorem i38_cubic_q0_short_checked (j : Fin 3) :
    i38CubicQRSlot 0 (j.val+2)=MonicCoefficientModel.coeff (i38CubicDeckQ 0) j := by
  fin_cases j <;> decide

theorem i38_cubic_q1_short_checked (j : Fin 3) :
    i38CubicQ1Short j=MonicCoefficientModel.coeff (i38CubicDeckQ 1) j := by
  fin_cases j <;> decide

theorem i38_cubic_q2_short_checked :
    i38CubicQ2Short=MonicCoefficientModel.coeff (i38CubicDeckQ 2) (0:Fin 3) := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
