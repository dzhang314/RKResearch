module

public import SDIRKSevenAAFourFiniteData
public import SDIRKSevenAAFourSums
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix BigOperators

variable {K : Type*} [Field K] [CharZero K]

def aaFourHorizon (i : Fin 4) (z : K) : K :=
  ((fourData i).lead:K)*z^(fourData i).degree+aaIntHorner z (fourData i).low

def aaFourTag (i : Fin 4) : K := ((fourData i).tag:K)

theorem aa_four_index_of_small {s : K} (small : aaSmallSum s) :
    ∃ i : Fin 4, s=aaFourTag i := by
  rcases small with e|e|e|e
  · exact ⟨0, by simpa [aaFourTag,fourData,fourEntry0] using e⟩
  · exact ⟨1, by simpa [aaFourTag,fourData,fourEntry1] using e⟩
  · exact ⟨2, by simpa [aaFourTag,fourData,fourEntry2] using e⟩
  · exact ⟨3, by simpa [aaFourTag,fourData,fourEntry3] using e⟩

set_option maxHeartbeats 11200000 in
set_option maxRecDepth 4096 in
theorem aa_four_determinant_exact (i : Fin 4) (z : K) :
    cubicBezoutDet (aaSymQ (aaFourTag i) z) (aaSymBare (aaFourTag i) z)=
      48*z^(4+(fourData i).strip)*aaFourHorizon i z := by
  unfold cubicBezoutDet
  rw [Matrix.det_fin_three]
  fin_cases i <;>
    norm_num [aaSymQ,aaSymBare,aaFourTag,aaFourHorizon,cubicBezout,coeffWedge,
      fourData,fourEntry0,fourEntry1,fourEntry2,fourEntry3,aaIntHorner,List.foldr] <;>
    ring

/-- Each horizon factor is checked as a complete one-variable
polynomial identity. There is no appeal to the full bivariate table. -/
theorem aa_four_horizon_zero_of_actual {z u v : K} (point : AAAlgebraicPoint z u v)
    (i : Fin 4) (tag : u+v=aaFourTag i) : aaFourHorizon i z=0 := by
  have e := aa_w_bezout_zero point
  rw [tag,aa_four_determinant_exact] at e
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ point.z0))

#print axioms aa_four_determinant_exact
#print axioms aa_four_horizon_zero_of_actual

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
