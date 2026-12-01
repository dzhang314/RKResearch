module
public import ERK12WidthEighteenVisibleRelativeSpill
public import ERK12WidthEighteenRelativeDelayedModel
public import ERK12WidthEighteenVisibleExactCore
public import ERK12WidthEighteenQZeroSpreadRankOne

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive
open scoped Matrix
noncomputable section

/-- A fully observed original delayed chart: original six-slot
retained cutoff, exact exterior sextic, original cyclic quintic
and sextic spread, and normalized terminal scalar numerator.
No order conditions on the retained quotient are supplied. -/
structure SharpVisibleDelayedFrame {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K) where
  Ret : SharpPaidRetraction A b
  chronological : Ret.TailDeletionsOnly
  cut : Fin 18
  valid : SharpRetainedCut Ret.kept cut
  keepEarly : ∀ i : Fin 18,i < cut → i ∈ Ret.kept
  η : Fin 18 → K
  late : LateAt cut.val η
  outside : η ∉ sharpForwardClockSpread A
  line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η
  r : ℕ
  w : Fin 18 → K
  positiveHead : 1 ≤ r
  capHead : r≤4
  trueHeadRank : finrank K ((zeroSpace A 5).map (diag b))=r
  coreRank : finrank K (sharpRawAnchoredBalanced A b)+r=5
  quintic : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r
  head : sharpForwardClockSpread A=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1)
  slotDebit : (physicalZeroSites b).card+2*r≤10
  rawClockDebit : (sharpRawHClockSites A b).card+r≤4
  g : Fin 18 → K
  gCore : g∈sharpRawAnchoredBalanced A b
  Q : K[X]
  α : K
  degree : Q.degree<((r+1:ℕ):WithBot ℕ)
  relation : unitSixModel A=sharpNormalizedTerminal b+g+weightedEval (nodes A) w Q+α • η

theorem actual_sharp_visible_delayed_frame {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b)≠⊥) : Nonempty (SharpVisibleDelayedFrame A b) := by
  obtain ⟨Ret,tidy,cut,C,keep,spill⟩ := actual_sharp_visible_genuine_relative_late_spill strict ho f6 live
  obtain ⟨η,late,outside,line⟩ := actual_sharp_relative_spill_line strict ho f6 spill
  obtain ⟨r,w,r1,r4,realRank,rank,pure,head,debit,clockDebit⟩ :=
    actual_sharp_visible_moving_head_rank strict ho f6 live
  obtain ⟨g,gCore,Q,α,degree,relation⟩ := actual_sharp_delayed_terminal_from_spread_line strict ho f6 line head
  exact ⟨⟨Ret,tidy,cut,C,keep,η,late,outside,line,r,w,r1,r4,realRank,rank,
    pure,head,debit,clockDebit,g,gCore,Q,α,degree,relation⟩⟩

/-- For an actual real visible delayed chart of length one,
the normalized terminal numerator cannot vanish. In particular
the zero-numerator stratum is excluded by original HasOrder, not
by adding a model-clock or other measured visibility assumption. -/
theorem actual_real_sharp_visible_frame_rank_one_Q_ne_zero
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (F : SharpVisibleDelayedFrame A b) (rOne : F.r=1) : F.Q≠0 := by
  intro zero
  have cap := F.slotDebit
  rw [rOne] at cap
  have few : (physicalZeroSites b).card≤8 := by omega
  have head := F.head
  have rank := F.coreRank
  rw [rOne] at head rank
  have rel := F.relation
  rw [zero,map_zero,add_zero] at rel
  exact actual_real_qzero_spread_rank_one_false strict ho f6 F.Ret F.valid F.keepEarly few F.late
    F.line head rank F.gCore rel

/-- In this actual rank-one sharp visible case, existence produces
a genuinely nonzero affine numerator, not merely an affine degree
cap admitting the zero chart. It does not exclude nonzero numerators. -/
theorem actual_real_sharp_visible_rank_one_nonzero_delayed_frame
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (rOne : finrank ℝ ((zeroSpace A 5).map (diag b))=1) :
    ∃ F : SharpVisibleDelayedFrame A b,F.r=1 ∧ F.Q≠0 := by
  have nontrivial : (zeroSpace A 5).map (diag b)≠⊥ := by
    intro zero
    rw [zero,finrank_bot] at rOne
    omega
  obtain ⟨F⟩ := actual_sharp_visible_delayed_frame strict ho f6 nontrivial
  have one := F.trueHeadRank.symm.trans rOne
  exact ⟨F,one,actual_real_sharp_visible_frame_rank_one_Q_ne_zero strict ho f6 F one⟩

#print axioms actual_sharp_visible_delayed_frame
#print axioms actual_real_sharp_visible_frame_rank_one_Q_ne_zero
#print axioms actual_real_sharp_visible_rank_one_nonzero_delayed_frame

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
