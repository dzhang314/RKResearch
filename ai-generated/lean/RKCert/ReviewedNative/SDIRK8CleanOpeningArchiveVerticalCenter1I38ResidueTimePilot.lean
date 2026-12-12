module

public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicModel
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The literal five-slot data is only a candidate. This pilot
checks one separately typed square in the time model, using
the five output coefficients in isolation. No other power,
gate, moment or terminal expression is reduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

abbrev I38CubicTime (n : ℕ) := I38JetModel I38ResidueCubic n

def i38CubicDataZero : I38ResidueTriple := (0,0,0)

noncomputable def i38CubicTimeData (n : ℕ) (data : List I38ResidueTriple) : I38CubicTime n :=
  ofCoeffs (fun j=>i38CubicPack (data.getD j.val i38CubicDataZero))

noncomputable def i38CubicTimeDiagonal : I38CubicTime 4 := i38CubicTimeData 4 i38ResidueReplayG

noncomputable def i38CubicTimePower (k : Fin 8) : I38CubicTime 4 :=
  i38CubicTimeData 4 (i38ResidueReplayGPower.getD k.val [])

theorem i38_cubic_time_two_checked :
    i38CubicTimeDiagonal*i38CubicTimeDiagonal=i38CubicTimePower 2 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
