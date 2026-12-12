module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResiduePowers34
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only the last three time-model powers, from separately
checked predecessor literals. Their transport does not unfold
the modeled multiplication or compute another cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_time_power_step5 :
    i38CubicTimePower 4*i38CubicTimeDiagonal=i38CubicTimePower 5 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_time_power_step6 :
    i38CubicTimePower 5*i38CubicTimeDiagonal=i38CubicTimePower 6 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_time_power_step7 :
    i38CubicTimePower 6*i38CubicTimeDiagonal=i38CubicTimePower 7 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_time_powers (k : Fin 8) :
    i38CubicTimeDiagonal^k.val=i38CubicTimePower k := by
  let G:=i38CubicTimeDiagonal
  have g₂ : G^2=i38CubicTimePower 2 := by
    rw [pow_two]
    exact i38_cubic_time_two_checked
  have g₃ : G^3=i38CubicTimePower 3 := by
    rw [pow_succ,g₂]
    exact i38_cubic_time_power_step3
  have g₄ : G^4=i38CubicTimePower 4 := by
    rw [pow_succ,g₃]
    exact i38_cubic_time_power_step4
  have g₅ : G^5=i38CubicTimePower 5 := by
    rw [pow_succ,g₄]
    exact i38_cubic_time_power_step5
  have g₆ : G^6=i38CubicTimePower 6 := by
    rw [pow_succ,g₅]
    exact i38_cubic_time_power_step6
  have g₇ : G^7=i38CubicTimePower 7 := by
    rw [pow_succ,g₆]
    exact i38_cubic_time_power_step7
  fin_cases k
  · change G^0=i38CubicTimePower 0
    rw [pow_zero]
    exact i38_cubic_time_power_zero
  · change G^1=i38CubicTimePower 1
    rw [pow_one]
    exact i38_cubic_time_power_one
  · exact g₂
  · exact g₃
  · exact g₄
  · exact g₅
  · exact g₆
  · exact g₇

theorem i38_cubic_time_power_coeff {R : Type*} [CommRing R] (f : I38ResidueCubic→+*R)
    (k : Fin 8) (j : Fin 5) :
    ((i38JetPoly f i38CubicTimeDiagonal)^k.val).coeff j.val=
      f (i38CubicPack ((i38ResidueReplayGPower.getD k.val []).getD j.val i38CubicDataZero)) := by
  let H:=i38JetPoly f i38CubicTimeDiagonal
  have hm : i38JetMk R 4 H=i38JetMap f 4 i38CubicTimeDiagonal :=
    (i38_jet_map_read f 4 i38CubicTimeDiagonal).symm
  have e : i38JetMk R 4 (H^k.val)=i38JetMap f 4 (i38CubicTimePower k) := by
    rw [←i38_cubic_time_powers k,map_pow,map_pow,hm]
  have c:=i38_jet_map_coeff f 4 (H^k.val) (i38CubicTimePower k) e j
  simpa only [H,i38CubicTimePower,i38CubicTimeData,coeff_ofCoeffs] using c

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
