module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedWJ
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedJW
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedJJ
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateJoin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Close the actual finite gate using the independently paid
moment bands and four normalized column comparisons. The clean
constant is linked by an integer identity before any model cast. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter2Model (rawGate)

local instance : Fact (1<1031) := ⟨by decide⟩

private theorem i38_cubic_time_clean_opening :
    (559:I38CubicTime 4)^2=1+2*(559:I38CubicTime 4) := by
  have z : (1031:ZMod 1031)=0 := ZMod.natCast_self 1031
  have q : (1031:I38ResidueCubic)=0 :=
    congrArg (MonicCoefficientModel.constant (m:=i38ResidueCubicTail)) z
  have t : (1031:I38CubicTime 4)=0 :=
    congrArg (MonicCoefficientModel.constant (m:=i38JetTail I38ResidueCubic 4)) q
  have e : (559:ℤ)^2=1+2*559+302*1031 := by norm_num
  have e' := congrArg (Int.castRingHom (I38CubicTime 4)) e
  simpa only [map_pow,map_add,map_mul,map_one,map_ofNat,t,mul_zero,add_zero] using e'

theorem i38_cubic_all_normalized_stock_fits (i : Fin 4) :
    normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedData i := by
  rw [i38_cubic_stock_normalized_fits i i38_cubic_time_clean_opening
    (i38_cubic_all_moment_slots i)]
  fin_cases i
  · exact i38_cubic_normalized_jj_checked
  · exact i38_cubic_normalized_wj_checked
  · exact i38_cubic_normalized_jw_checked
  · exact i38_cubic_normalized_ww_checked

theorem i38_cubic_literal_gate_zero :
    rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0 :=
  i38_cubic_gate_with_stock_columns i38_cubic_all_normalized_stock_fits

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
