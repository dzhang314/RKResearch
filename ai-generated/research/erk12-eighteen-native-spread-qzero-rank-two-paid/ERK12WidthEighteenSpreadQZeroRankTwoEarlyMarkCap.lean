module
public import ERK12WidthEighteenQZeroRankTwoEarlyMarkCap
public import ERK12WidthEighteenSpreadQZeroBeforeFifthPayment
public import ERK12WidthEighteenQZeroFourthOpening

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Three distinct early marks would kill the genuine degree-two
output head at the fifth opening, but the literal free cardinal
has a nonzero diagonal primitive read there. -/
theorem actual_spread_qzero_rank_two_early_marks_le_two
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} {M : Finset K} {w : Fin 18→K}
    (T : SharpQZeroFiveOpenings A b w cut M 2)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0) :
    (sharpNonmodelMarked A b w M T.last).card ≤ 2 := by
  let a := nodes A T.last
  let f := cardinalInput a
  let H := sharpNonmodelMarked A b w M T.last
  have r := (model _).mp T.lastMem
  have le : T.last ≤ T.base := by change T.last.val ≤ T.base.val; rw [T.step]; exact Nat.le_succ _
  have first (x : K) (xo : x ∈ sharpModelOpened A b M T.last) :
      f.eval x*T.slope x=(0:K[X]).eval x := by
    rw [sharp_five_openings_last_model_set T] at xo
    rw [show f.eval x=0 from cardinal_input_other_zero a x (Finset.ne_of_mem_erase xo) r
      ((model _).mp (Finset.mem_of_mem_erase xo)),zero_mul,eval_zero]
  obtain ⟨P,Pd,paid,van⟩ := actual_spread_qzero_paid_before_fifth strict ho f6 T le le_rfl
    T.step.le late line pure head core Qzero model f 0 (cardinal_input_degree _)
    (cardinal_input_anchored _) (by simp) first (fun _ _=>eval_zero)
  have mk := sharp_model_row_leaves_nonmodel_head_events (b:=b) (w:=w) T.step T.lastMem
  rw [mk] at van
  change H.card ≤ 2
  by_contra few
  have lt : P.natDegree < H.card := by omega
  have z : P=0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero H
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)) van
  have e := paid a (show a ∈ sharpModelOpened A b M T.base by rw [T.full]; exact T.lastMem)
  rw [z,eval_zero] at e
  exact mul_ne_zero (cardinal_input_primitive_nonzero a a r r) (T.nz a T.lastMem) e

#print axioms actual_spread_qzero_rank_two_early_marks_le_two
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
