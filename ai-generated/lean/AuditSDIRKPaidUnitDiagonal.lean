module

import RKCert.ReviewedNative.SDIRKPaidUnitDiagonal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open RKResearch.Certified
open PaidDiagonalParameter PaidLocalizedNewtonTail SDIRKRetainedDecoder TwoDonorDense
open TwoOrderMomentTail

#check @ExactTableauAt
#check @exists_paidExactOneSpareSumAt
#check @exists_paidExactUnitDiagonalOneSpareSum
#check @exists_paidExactUnitDiagonalOneSpare
#print axioms paidFactorial
#print axioms toPaid_diagonal
#print axioms toPaid_coefficient
#print axioms fieldMap_injective
#print axioms fieldMap_diagonal_ne_zero
#print axioms pure_predecessor_of_cast_ne_zero
#print axioms powerAdjoints_map_fieldAt
#print axioms exists_completionAt
#print axioms CompletionAt.toRawAt
#print axioms literalLiftAt
#print axioms folded_nextMomentAt
#print axioms terminalAt
#print axioms paid_oneSpare_blockPreparationAt
#print axioms exists_paidExactOneSpareSumAt
#print axioms exists_paidExactOneSpareBoundAt
#print axioms exists_paidExactUnitDiagonalOneSpareSum
#print axioms exists_paidExactUnitDiagonalOneSpare

private theorem blockSumEleven :
    (∑ j ∈ Finset.range (11-5), (4+j+Nat.sqrt (4*(5+j))+6)) = 105 := by
  have n20 : Nat.sqrt 20 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n24 : Nat.sqrt 24 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n28 : Nat.sqrt 28 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n32 : Nat.sqrt 32 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n36 : Nat.sqrt 36 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n40 : Nat.sqrt 40 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
  norm_num [Finset.sum_range_succ,n20,n24,n28,n32,n36,n40]

/-- The common diagonal differs from one by a nonzero square-zero
element. At the same time the next bush size is nonunit; its cleared
defect still survives this genuinely noninjective specialization. -/
theorem prescribedTwentyTwoMod529 :
    ∃ s : ℕ, s≤196 ∧ ∃ T : ExactTableauAt (ZMod 529) 24 22 s,
      scalarMoment T.b (clocks T.A) 22=0 ∧
        ∃ head : Fin 23 ↪ Fin s, clocks T.A (head 22)=22 := by
  let _ : Fact (1 < 529) := ⟨by decide⟩
  have pay : IsUnit (Nat.factorial 22 : ZMod 529) := IsUnit.of_mul_eq_one 344 (by decide)
  have unit : IsUnit (24 : ZMod 529) := IsUnit.of_mul_eq_one 507 (by decide)
  obtain ⟨s,budget,T,zero,head,mark⟩ :=
    exists_paidExactUnitDiagonalOneSpareSum (N:=11) (eps:=0) (by decide) (by decide) pay 24 unit
  have cost : oneSpareRefinedWidth 11 0=196 := by
    unfold oneSpareRefinedWidth
    rw [blockSumEleven]
  exact ⟨s,cost ▸ budget,T,zero,head,mark 22⟩

/-- An odd two-block train on the literal negative unit diagonal. -/
theorem prescribedTwentyThreeMod841 :
    ∃ s : ℕ, s≤206 ∧ ∃ T : ExactTableauAt (ZMod 841) (-1) 23 s,
      scalarMoment T.b (clocks T.A) 23=0 ∧
        ∃ head : Fin 24 ↪ Fin s, clocks T.A (head 23)=23 := by
  let _ : Fact (1 < 841) := ⟨by decide⟩
  have pay : IsUnit (Nat.factorial 23 : ZMod 841) := IsUnit.of_mul_eq_one 149 (by decide)
  obtain ⟨s,budget,T,zero,head,mark⟩ :=
    exists_paidExactUnitDiagonalOneSpareSum (N:=11) (eps:=1) (by decide) (by decide) pay (-1) isUnit_one.neg
  have cost : oneSpareRefinedWidth 11 1=206 := by
    unfold oneSpareRefinedWidth
    rw [blockSumEleven]
  exact ⟨s,cost ▸ budget,T,zero,head,mark 23⟩

example : (23 : ZMod 529) ≠ 0 ∧ (23 : ZMod 529)^2=0 ∧
    (24 : ZMod 529) ≠ 1 := by decide

#print axioms prescribedTwentyTwoMod529
#print axioms prescribedTwentyThreeMod841
