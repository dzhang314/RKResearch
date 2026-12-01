module
public import ERK12WidthEighteenSpreadQZeroLiteralFiveOpenings
public import ERK12WidthEighteenQZeroSpreadNoMissing
public import ERK12WidthEighteenVisibleQZeroForeignCap
public import ERK12WidthEighteenQZeroRankThreeReal
public import ERK12WidthEighteenSpreadQZeroR3NoOpeningMark
public import ERK12WidthEighteenSpreadQZeroR3OneOpeningMark
public import ERK12WidthEighteenSpreadQZeroR3TwoMarksBeforeFourth
public import ERK12WidthEighteenSpreadQZeroR3TwoMarksAfterFourth

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- Real sharp true late-line rank-three Q=0: select a literal fifth
opening from the measured original-stage budget and dispatch
its zero, one, and both placements of two early head marks.
All exact order statements refer to the original tableau. -/
theorem actual_real_spread_qzero_rank_three_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i ∈ Ret.kept)
    (fewRaw : (physicalZeroSites b).card≤8)
    (rawClockCap : (sharpRawHClockSites A b).card≤1)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ ℝ∙η)
    {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+3=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) : False := by
  obtain ⟨M,five,model,eventual⟩ := actual_real_qzero_spread_all_five_constants strict ho f6
    Ret C keepEarly fewRaw late line head rank core Qzero
  obtain ⟨T⟩ := actual_spread_qzero_select_literal_five_openings strict ho f6 Ret C keepEarly late
    line head rank core Qzero M five model eventual
  have le : T.last≤cut := by
    have a : T.last ≤ T.base := by change T.last.val ≤ T.base.val; rw [T.step]; omega
    exact a.trans T.measured
  have marks := actual_qzero_nonmodel_marks_le_raw_h_plus_one strict le core late Qzero M model (w:=w)
  have cap : (sharpFixedOpeningEvents A b w M T.slope T.base).card≤2 := by
    rw [T.baseEvents]
    omega
  let P : SharpRankThreePostOpenFrame A b w cut M :=
    ⟨T.last,T.base,T.step,T.measured,T.full,T.slope,T.nz,T.tied,cap,T.enough⟩
  let F : SharpRankThreeLiteralFifth A b w cut M :=
    ⟨P,T.lastMem,T.lastFree,T.observedOthers,sharp_model_row_leaves_nonmodel_head_events T.step T.lastMem⟩
  let B := sharpFifthOpeningMarkSet F
  have E : sharpFixedOpeningEvents A b w M F.frame.slope F.frame.base=B :=
    sharp_fifth_opening_has_exact_head_only_events F
  have small : B.card ≤ 2 := by rw [←E]; exact F.frame.fewAtBase
  by_cases zero : B.card=0
  · have empty : sharpFixedOpeningEvents A b w M F.frame.slope F.frame.base=∅ :=
      E.trans (Finset.card_eq_zero.mp zero)
    exact actual_real_spread_qzero_rank_three_no_opening_mark_false strict ho f6 late line pure
      head core Qzero five model F.frame empty
  by_cases one : B.card=1
  · exact actual_spread_qzero_rank_three_one_opening_mark_false strict ho f6 late line pure head
      core Qzero five model F one
  have two : B.card=2 := by omega
  obtain ⟨P⟩ := actual_qzero_two_marks_relative_to_fourth five F two
  rcases P.chronology with early|lateMark
  · exact actual_spread_qzero_rank_three_two_marks_before_fourth_false strict ho f6 late line head
      core Qzero five model F two P early
  · exact actual_spread_qzero_rank_three_two_marks_after_fourth_false strict ho f6 late line pure
      head core Qzero five model P lateMark

#print axioms actual_real_spread_qzero_rank_three_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
