module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Model
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4RearData
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Check the two bump fixtures, then the twelve compact
rear leg coefficients one at a time. The G²/G³ data were
already linked to the stock path and are not recomputed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicP4BumpLiteral : I38CubicTime 2 :=
  i38CubicTimeData 2 [(0,0,0),i38ResidueP4Slope,(0,0,0)]

noncomputable def i38CubicP4BumpSquareLiteral : I38CubicTime 2 :=
  i38CubicTimeData 2 [(0,0,0),(0,0,0),i38ResidueP4SlopeSquare]

noncomputable def i38CubicP4RearLiteral (i : Fin 4) : I38CubicTime 2 :=
  i38CubicTimeData 2 (i38ResidueP4RearLegs.getD i.val [])

theorem i38_cubic_p4_bump_literal :
    i38CubicShortBump=i38CubicP4BumpLiteral := by
  have h : i38CubicD^2=i38CubicPack i38ResidueP4Slope := by decide
  rw [i38CubicShortBump,h]
  apply Model.eq_fields
  intro j
  rw [i38_jet3_coeff_mul]
  fin_cases j <;> decide

theorem i38_cubic_p4_bump_square_literal :
    i38CubicShortBump^2=i38CubicP4BumpSquareLiteral := by
  rw [i38_cubic_p4_bump_literal,pow_two]
  apply Model.eq_fields
  intro j
  rw [i38_jet3_coeff_mul]
  fin_cases j <;> decide

theorem i38_cubic_p4_rear_literal :
    i38CubicP4Rear=i38CubicP4RearLiteral := by
  let g:=i38CubicShortG
  let g₂:=i38CubicShortPower 2
  let g₃:=i38CubicShortPower 3
  let w:=i38CubicShortBump
  have wb : w=i38CubicP4BumpLiteral := i38_cubic_p4_bump_literal
  have ws : w^2=i38CubicP4BumpSquareLiteral := i38_cubic_p4_bump_square_literal
  funext i
  fin_cases i
  · change -2*g₃*w-4*g₃*w^2=i38CubicP4RearLiteral 0
    rw [ws,wb]
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide
  · change -2*g₂-2*g₂*w+6*g₂*w^2=i38CubicP4RearLiteral 1
    rw [ws,wb]
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide
  · change 2*g+4*g*w=i38CubicP4RearLiteral 2
    rw [wb]
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide
  · change -2*w^2=i38CubicP4RearLiteral 3
    rw [ws]
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
