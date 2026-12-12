module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorStencils
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateComparison
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only the five residue gate coefficients and the two
already-double front factors in the supplied cofactor bank.
The signed cofactor clip supplies the exact stock-model link. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter2Model (gateOf rawGate)
open VerticalCenter1Sparse (centerOneRawReducedQ)

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_front_cofactor_initials (i : Fin 2) :
    I38TimeOrder 2 (i38CubicCofactorData (i.castLE (by decide : 2≤4))) := by
  intro j hj
  have k : j.val=0 ∨ j.val=1 := by omega
  have e : j=0 ∨ j=1 := by
    rcases k with z|z
    · exact Or.inl (Fin.ext z)
    · exact Or.inr (Fin.ext z)
  rcases e with rfl|rfl
  all_goals fin_cases i <;> decide

theorem i38_cubic_clipped_gate_zero : gateOf i38CubicCofactorData=0 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_gate_with_stock_columns
    (fit : ∀i,normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedData i) :
    rawGate i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear=0 := by
  let r:=i38CubicCofactorBank
  let s:=i38CubicCofactorData
  have z₀ : I38TimeOrder 2 (r 0) := by
    rw [show r 0=s 0 from i38_cubic_cofactor_0_checked]
    exact i38_cubic_front_cofactor_initials 0
  have z₁ : I38TimeOrder 2 (r 1) := by
    rw [show r 1=s 1 from i38_cubic_cofactor_1_checked]
    exact i38_cubic_front_cofactor_initials 1
  have col := funext fit
  unfold rawGate archiveRawNormalizedR
  rw [col]
  change gateOf r=0
  exact (i38_time_gate_clip r s i38_cubic_cofactor_0_checked i38_cubic_cofactor_1_checked
    z₀ z₁ i38_cubic_cofactor_tails.1 i38_cubic_cofactor_tails.2).trans i38_cubic_clipped_gate_zero

theorem i38_cubic_q012_with_stock_columns
    (fit : ∀i,normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedData i) (rear : I38TimeOrder 2 (rearGuard i38CubicTimeRear)) :
    let Q:=centerOneRawReducedQ i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear
    let P:=reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i38CubicCofactorData
    Q 0=P 0 ∧ Q 1=P 1 ∧ Q 2=P 2 := by
  let Q:=centerOneRawReducedQ i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear
  let P:=reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i38CubicCofactorData
  have col := funext fit
  change Q 0=P 0 ∧ Q 1=P 1 ∧ Q 2=P 2
  have q : Q=reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear
      i38CubicCofactorBank := by
    change reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear
      (archiveRawNormalizedR i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear)=_
    unfold archiveRawNormalizedR
    rw [col] <;> rfl
  rw [q]
  exact i38_time_reduced_q012_clip _ _ _ _ _ i38_cubic_cofactor_0_checked
    i38_cubic_cofactor_1_checked rear i38_cubic_cofactor_tails.1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
