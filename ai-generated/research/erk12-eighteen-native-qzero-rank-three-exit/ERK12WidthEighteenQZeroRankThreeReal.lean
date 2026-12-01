module
public import ERK12WidthEighteenQZeroR3NoOpeningMark
public import ERK12WidthEighteenQZeroR3OneOpeningMark
public import ERK12WidthEighteenQZeroR3TwoMarksBeforeFourth
public import ERK12WidthEighteenQZeroR3TwoMarksAfterFourth

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- Real sharp all-raw rank-three Q=0: select a literal fifth
opening from the measured original-stage budget and dispatch
its zero, one, and both placements of two early head marks.
All exact order statements refer to the original tableau. -/
theorem actual_real_qzero_rank_three_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i ∈ Ret.kept)
    (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+3=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) : False := by
  obtain ⟨M,five,model,eventual⟩ := actual_real_qzero_all_five_constants strict ho f6 allRaw
    Ret C keepEarly spill late line head rank core Qzero
  obtain ⟨T⟩ := actual_qzero_rank_three_postopen_frame strict ho f6 allRaw Ret C keepEarly late
    line pure head rank core Qzero M five model eventual
  obtain ⟨F⟩ := select_actual_literal_fifth_opening five T
  let B := sharpFifthOpeningMarkSet F
  have E : sharpFixedOpeningEvents A b w M F.frame.slope F.frame.base=B :=
    sharp_fifth_opening_has_exact_head_only_events F
  have small : B.card ≤ 2 := by rw [←E]; exact F.frame.fewAtBase
  by_cases zero : B.card=0
  · have empty : sharpFixedOpeningEvents A b w M F.frame.slope F.frame.base=∅ :=
      E.trans (Finset.card_eq_zero.mp zero)
    exact actual_real_qzero_rank_three_no_opening_mark_false strict ho f6 allRaw late line pure
      head core Qzero five model F.frame empty
  by_cases one : B.card=1
  · exact actual_qzero_rank_three_one_opening_mark_false strict ho f6 allRaw late line pure head
      core Qzero five model F one
  have two : B.card=2 := by omega
  obtain ⟨P⟩ := actual_qzero_two_marks_relative_to_fourth five F two
  rcases P.chronology with early|lateMark
  · exact actual_qzero_rank_three_two_marks_before_fourth_false strict ho f6 allRaw late line head
      core Qzero five model F two P early
  · exact actual_qzero_rank_three_two_marks_after_fourth_false strict ho f6 allRaw late line pure
      head core Qzero five model P lateMark

#print axioms actual_real_qzero_rank_three_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
