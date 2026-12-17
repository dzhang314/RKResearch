module

import RKCert.ReviewedNative.SDIRKPaidRingOneSpareLeading
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open RKResearch.Certified
open PaidLocalizedNewtonTail SDIRKHeadGrid

/-- A real overlap in a paid coefficient ring: head ordinal two and
pin ordinal one are both −2. The same head-only solve still matches
all four ordinary moments and sends the next moment to zero. -/
theorem centeredHeadMomentsFourMod25 :
    let paid : IsUnit (Nat.factorial 4 : ZMod 25) := IsUnit.of_mul_eq_one 24 (by decide)
    let G := centered paid (by decide : 2≤4)
    let labels := Equiv.refl (Fin 5)
    let c := separatedClocksOn (a:=2) G.clock labels
    let w := separatedWeightsOn (a:=2) paid G.clock labels
    c (.inl 2)=c (.inr 1) ∧ w (.inr 1)=1 ∧
      ∀ k : Fin 5, scalarMoment w c k.val=targets paid 4 k := by
  dsimp only
  refine ⟨by decide,rfl,?_⟩
  exact separated_momentsOn _ le_rfl _ _

/-- Same backend, literal old grid and declared output types. -/
example (paid : IsUnit (Nat.factorial 4 : ZMod 25)) (k : Fin 5) :
    scalarMoment (separatedWeights (a:=2) paid (Equiv.refl (Fin 5)))
      (separatedClocks (Equiv.refl (Fin 5))) k.val=targets paid 4 k :=
  separated_momentsOn paid le_rfl (ordinary paid) (Equiv.refl (Fin 5)) k

#check @PaidHeadGrid.separated_of_le
#check @centeredClock_range_iff
#check @separated_momentsOn
#print axioms PaidHeadGrid.separated_of_le
#print axioms ordinary
#print axioms centered
#print axioms centeredClock_range_iff
#print axioms centeredClock_even
#print axioms weights_moment
#print axioms separated_momentsOn
#print axioms centeredHeadMomentsFourMod25

open SDIRKRetainedDecoder TwoDonorDense

#check @HeadsOn.append
#check @RawLiftOn.heads
#check @executeFromEightOrNineOn
#check @localized_literalLiftOn
#check @localized_liftProviderOn
#check @localized_terminalOn
#check @exists_paidExactDiagonalOneOneSpareSumOn
#check @exists_paidExactDiagonalOneOneSpareCentered
#print axioms HeadsOn.append
#print axioms RawLiftOn.heads
#print axioms executeFromEightOrNineOn
#print axioms localized_literalLiftOn
#print axioms localized_liftProviderOn
#print axioms localized_terminalOn
#print axioms exists_paidExactDiagonalOneOneSpareSumOn
#print axioms exists_paidExactDiagonalOneOneSpareCentered

private theorem blockSumEleven :
    (∑ j ∈ Finset.range (11-5), (4+j+Nat.sqrt (4*(5+j))+6)) = 105 := by
  have n20 : Nat.sqrt 20 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n24 : Nat.sqrt 24 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n28 : Nat.sqrt 28 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n32 : Nat.sqrt 32 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n36 : Nat.sqrt 36 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
  have n40 : Nat.sqrt 40 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
  norm_num [Finset.sum_range_succ,n20,n24,n28,n32,n36,n40]

/-- A genuine two-block train over a ring with nonzero square-zero
next tree size. Both extremes are actual final head coordinates. -/
theorem actualCenteredEvenMod529 :
    ∃ s : ℕ, s≤196 ∧ ∃ T : ExactTableau (ZMod 529) 22 s, ∃ head : Fin 23 ↪ Fin s,
      clocks T.A (head 22)=(-22 : ZMod 529) ∧ clocks T.A (head 21)=(22 : ZMod 529) := by
  let _ : Fact (1 < 529) := ⟨by decide⟩
  have pay : IsUnit (Nat.factorial 22 : ZMod 529) := IsUnit.of_mul_eq_one 344 (by decide)
  obtain ⟨s,budget,T,head,mark⟩ :=
    exists_paidExactDiagonalOneOneSpareCentered (N:=11) (eps:=0) (by decide) (by decide) pay
  have cost : oneSpareRefinedWidth 11 0=196 := by
    unfold oneSpareRefinedWidth
    rw [blockSumEleven]
  exact ⟨s,cost ▸ budget,T,head,(mark 22).trans (by decide),(mark 21).trans (by decide)⟩

/-- The odd terminal includes its additional positive endpoint, while
the negative endpoint remains the same physical label. -/
theorem actualCenteredOddMod841 :
    ∃ s : ℕ, s≤206 ∧ ∃ T : ExactTableau (ZMod 841) 23 s, ∃ head : Fin 24 ↪ Fin s,
      clocks T.A (head 22)=(-22 : ZMod 841) ∧ clocks T.A (head 23)=(24 : ZMod 841) := by
  let _ : Fact (1 < 841) := ⟨by decide⟩
  have pay : IsUnit (Nat.factorial 23 : ZMod 841) := IsUnit.of_mul_eq_one 149 (by decide)
  obtain ⟨s,budget,T,head,mark⟩ :=
    exists_paidExactDiagonalOneOneSpareCentered (N:=11) (eps:=1) (by decide) (by decide) pay
  have cost : oneSpareRefinedWidth 11 1=206 := by
    unfold oneSpareRefinedWidth
    rw [blockSumEleven]
  exact ⟨s,cost ▸ budget,T,head,(mark 22).trans (by decide),(mark 23).trans (by decide)⟩

example : (23 : ZMod 529) ≠ 0 ∧ (23 : ZMod 529)^2=0 := by decide

#print axioms actualCenteredEvenMod529
#print axioms actualCenteredOddMod841
