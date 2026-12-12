module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4FrontWeights
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4MassLadder
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4PushStrict
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Twelve coefficient checks for one front, using scalar
weight multiplication and fixed three-slot products only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

private theorem i38_p4_front_coeff_neg (x : I38CubicTime 2) (j : Fin 3) :
    MonicCoefficientModel.coeff (-x) j= -MonicCoefficientModel.coeff x j := by
  change MonicCoefficientModel.coeff (MonicCoefficientModel.neg x) j=_
  simp only [MonicCoefficientModel.neg,MonicCoefficientModel.scale,coeff_ofCoeffs,neg_one_mul]

theorem i38_cubic_p4_front_true_literal :
    i38CubicP4Front true=i38CubicP4FrontLiteral true := by
  rw [i38_cubic_p4_front_scaled]
  let g:=i38CubicShortG
  let g₂:=i38CubicShortPower 2
  let n:=i38CubicDeckQ 1
  let d:=i38CubicDeckQ 0
  let c₀:=i38P4FrontWeight 0
  let c₁:=i38P4FrontWeight 1
  let c₂:=i38P4FrontWeight 2
  funext i
  apply Model.eq_fields
  intro j
  fin_cases i
  · change MonicCoefficientModel.coeff (-((n*g₂)*(c₀:I38CubicTime 2))) j=_
    simp only [i38_p4_front_coeff_neg,i38_jet3_coeff_mul_nat]
    simp only [i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · change MonicCoefficientModel.coeff ((d*g₂)*(c₀:I38CubicTime 2)-(n*g)*(c₁:I38CubicTime 2)) j=_
    simp only [i38_jet3_coeff_diff,i38_jet3_coeff_mul_nat]
    simp only [i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · change MonicCoefficientModel.coeff ((d*g)*(c₁:I38CubicTime 2)+(d*g)*(c₁:I38CubicTime 2)-
      n*(c₂:I38CubicTime 2)) j=_
    simp only [i38_jet3_coeff_diff,i38_jet3_coeff_add,i38_jet3_coeff_mul_nat]
    simp only [i38_jet3_coeff_mul]
    fin_cases j <;> decide
  · change MonicCoefficientModel.coeff (d*(c₂:I38CubicTime 2)+d*(c₂:I38CubicTime 2)+d*(c₂:I38CubicTime 2)) j=_
    simp only [i38_jet3_coeff_add,i38_jet3_coeff_mul_nat]
    fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
