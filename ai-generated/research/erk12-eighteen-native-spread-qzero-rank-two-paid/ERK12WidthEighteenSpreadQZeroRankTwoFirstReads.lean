module
public import ERK12WidthEighteenQZeroRankTwoFirstReads
public import ERK12WidthEighteenQZeroRankTwoThreeEvents
public import ERK12WidthEighteenSpreadQZeroPaidMarkStep
public import ERK12NativeAnchoredScalarSurjection
public import ERK12NativeRankTwoFirstTwoProfile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At an empty opening base, both first literal rank-two events
are paid by original grades five and six. The one-line second
test does not assume either event is foreign. -/
theorem actual_spread_qzero_rank_two_first_two_reads
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (T : SharpQZeroFiveOpenings A b w cut M 2) (E : SharpRankTwoThreeEvents T) :
    nodes A E.i=1 ∧ nodes A E.u=7/12 ∧ ∃ k : K,k≠0 ∧
      ∀ x∈M,(T.slope x)⁻¹=k*fixedRankTwoWeight x := by
  let a := nodes A E.i
  let d := nodes A E.u
  let Z (x : K) := (T.slope x)⁻¹
  have x0 (x : K) (xm : x∈M) : x≠0 := by
    intro p
    have r := (model x).mp xm
    rw [p] at r
    norm_num [originalLobattoClockD] at r
  have z0 (x : K) (xm : x∈M) : Z x≠0 := inv_ne_zero (T.nz x xm)
  have iJ : E.i ≤ E.j := by change E.i.val ≤ E.j.val; rw [E.firstStep]; exact Nat.le_succ _
  have uV : E.u ≤ E.v := by change E.u.val ≤ E.v.val; rw [E.nextStep]; exact Nat.le_succ _
  have sT : E.s ≤ E.t := by change E.s.val ≤ E.t.val; rw [E.lastStep]; exact Nat.le_succ _
  have vC := E.later.trans (sT.trans E.last)
  have uC := uV.trans vC
  have jC := E.middle.trans uC
  have iC := iJ.trans jC
  have old : SharpClockMarkState A b w E.i M ∅ T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix E.base T.tied
    rwa [E.none] at st
  have new : SharpClockMarkState A b w E.j M (insert a ∅) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (E.base.trans iJ) T.tied
    rw [E.first] at st
    simpa only [Finset.insert_empty] using st
  have nextOld : SharpClockMarkState A b w E.u M ({a}:Finset K) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (E.base.trans (iJ.trans E.middle)) T.tied
    rwa [E.beforeNext] at st
  have nextNew : SharpClockMarkState A b w E.v M (insert d ({a}:Finset K)) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (E.base.trans (iJ.trans (E.middle.trans uV))) T.tied
    rwa [E.next] at st
  have pay1 := actual_spread_qzero_paid_mark_step strict ho f6 iC jC E.firstStep.le late line
    pure head core Qzero five model x0 T.nz (by simp : a ∉ (∅:Finset K))
    (s:=1) (by simp) old new
  have read1 : ∀ P : K[X],P.natDegree ≤ 1 → ∃ Q : K[X],Q.natDegree ≤ 1 ∧
      ∀ x∈M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*Q.eval x := by
    simpa only [Z,finiteClockFactors,Finset.prod_empty,eval_one,one_div] using pay1
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 Z a 1 M
    (fun _ hx=>hx) (by rw [five]; decide) z0 read1
  let V (x : K) := (x-a)*Z x
  have pay2 := actual_spread_qzero_paid_mark_step strict ho f6 uC vC E.nextStep.le late line
    pure head core Qzero five model x0 T.nz
    (by simpa only [Finset.mem_singleton] using E.different)
    (s:=0) (by rw [Finset.card_singleton]) nextOld nextNew
  have read2 : ∀ P : K[X],P.natDegree ≤ 0 → ∃ Q : K[X],Q.natDegree ≤ 0 ∧
      ∀ x∈M,(primitive (anchoredGridInput M V P)).eval x=(x-d)*V x*Q.eval x := by
    simpa only [V,Z,finiteClockFactors,Finset.prod_singleton,eval_sub,eval_X,eval_C,div_eq_mul_inv] using pay2
  obtain ⟨Q,Qd,read⟩ := read2 1 (by simp)
  have ct : Q=C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_antisymm Qd (Nat.zero_le _))
  have coeff (x : K) : Q.eval x=Q.coeff 0 := by conv_lhs => rw [ct,eval_C]
  apply fixed_rank_two_first_two_profile five (fun x xm=>(model x).mp xm) E.different z0 F (Q.coeff 0)
  intro x xm
  have r := read x xm
  rw [coeff] at r
  change _=V x*((x-d)*Q.coeff 0)
  linear_combination r

#print axioms actual_spread_qzero_rank_two_first_two_reads
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
