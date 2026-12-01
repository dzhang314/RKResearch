module
public import ERK12WidthEighteenQZeroSpreadNoMissing
public import ERK12WidthEighteenQZeroRankTwoReal
public import ERK12WidthEighteenQZeroRealModels
public import ERK12WidthEighteenSpreadQZeroRankTwoNoEarlyMark
public import ERK12WidthEighteenSpreadQZeroRankTwoEarlyMarkCap
public import ERK12WidthEighteenSpreadQZeroRankTwoOneBeforeFourth
public import ERK12WidthEighteenSpreadQZeroRankTwoTwoBeforeFourth
public import ERK12WidthEighteenSpreadQZeroRankTwoLaterMarkFalse

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- All real actual sharp true late-line rank-two zero delayed numerator
chronologies are impossible. The zero, one, and two early mark
cases use only literal original-stage events and paid inputs. -/
theorem actual_real_spread_qzero_rank_two_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i ∈ Ret.kept) (fewRaw : (physicalZeroSites b).card≤8)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ ℝ∙η)
    {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+2=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) : False := by
  obtain ⟨M,five,model,eventual⟩ := actual_real_qzero_spread_all_five_constants strict ho f6 Ret C
    keepEarly fewRaw late line head rank core Qzero
  obtain ⟨T⟩ := actual_spread_qzero_select_literal_five_openings strict ho f6 Ret C keepEarly
    late line head rank core Qzero M five model eventual
  let H := sharpNonmodelMarked A b w M
  have small : (H T.last).card ≤ 2 :=
    actual_spread_qzero_rank_two_early_marks_le_two strict ho f6 T late line pure head core Qzero model
  by_cases none : (H T.last).card=0
  · apply actual_spread_qzero_rank_two_empty_opening_base_false strict ho f6 late line pure head
      core Qzero five model T
    exact T.baseEvents.trans (Finset.card_eq_zero.mp none)
  obtain ⟨F⟩ := sharp_qzero_select_literal_fourth_opening five T
  have subset₀ : H F.o ⊆ H T.last :=
    clock_block_event_set_mono (nodes A) (sharpRawAnchoredBalanced A b)
      (sharpNonmodelMarkData M w) F.prior
  have cap := Finset.card_le_card subset₀
  by_cases more : (H F.o).card < (H T.last).card
  · obtain ⟨E⟩ := sharp_qzero_select_last_between_mark F more
    exact actual_spread_qzero_rank_two_mark_between_fourth_fifth_false strict ho f6 E late line
      pure head core Qzero five model small
  have eq : H F.o=H T.last := Finset.eq_of_subset_of_card_le subset₀ (by omega)
  by_cases one : (H T.last).card=1
  · exact actual_spread_qzero_rank_two_one_mark_before_fourth_false strict ho f6 F late line
      pure head core Qzero five model eq one
  have two : (H F.o).card=2 := by rw [eq]; omega
  exact actual_spread_qzero_rank_two_two_marks_before_fourth_false strict ho f6 F late line
    pure head core Qzero five model two

#print axioms actual_real_spread_qzero_rank_two_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
