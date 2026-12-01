module
public import ERK12WidthEighteenSpreadCommonNonzeroReal
public import ERK12WidthEighteenSpreadQZeroRankTwoReal
public import ERK12WidthEighteenSpreadQZeroRankThreeReal
public import ERK12WidthEighteenSpreadQZeroRankFourReal
public import ERK12WidthEighteenSharpAllRawReal

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- The original strict real width-eighteen equality chart, with
real pure sextic rank seven and true visible quintic, is impossible. -/
theorem actual_real_sharp_visible_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b)≠⊥) : False := by
  obtain ⟨F⟩ := actual_sharp_visible_delayed_frame strict ho f6 live
  have eqQ := actual_real_sharp_visible_frame_Q_eq_zero strict ho f6 F
  have rel := F.relation
  rw [eqQ,map_zero,add_zero] at rel
  have head := F.head
  have quintic := F.quintic
  have coreRank := F.coreRank
  have r1 := F.positiveHead
  have r4 := F.capHead
  have slot := F.slotDebit
  have fewRaw : (physicalZeroSites b).card≤8 := by omega
  have splits : F.r=1 ∨ F.r=2 ∨ F.r=3 ∨ F.r=4 := by omega
  rcases splits with one|two|three|four
  · exact (actual_real_sharp_visible_frame_rank_one_Q_ne_zero strict ho f6 F one) eqQ
  · rw [two] at head quintic coreRank
    exact actual_real_spread_qzero_rank_two_false strict ho f6 F.Ret F.valid F.keepEarly
      fewRaw F.late F.line quintic head coreRank F.gCore rel
  · rw [three] at head quintic coreRank
    have clock := F.rawClockDebit
    rw [three] at clock
    exact actual_real_spread_qzero_rank_three_false strict ho f6 F.Ret F.valid F.keepEarly
      fewRaw (by omega) F.late F.line quintic head coreRank F.gCore rel
  · rw [four] at head quintic coreRank
    exact actual_real_spread_qzero_rank_four_false strict ho f6 F.Ret F.valid F.keepEarly
      F.late F.line quintic head coreRank F.gCore rel

/-- The original real pure-sextic-rank-seven equality stratum
is excluded, whether or not the quintic is seen by the output.
The separate minimum sextic-rank-six case is not included. -/
theorem actual_real_sharp_width_eighteen_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) : False := by
  by_cases allRaw : zeroSpace A 5≤ghostSpace b
  · exact actual_real_sharp_all_raw_false strict ho f6 allRaw
  · apply actual_real_sharp_visible_false strict ho f6
    intro no
    apply allRaw
    intro v hv
    have w : diag b v ∈ (zeroSpace A 5).map (diag b) := Submodule.mem_map_of_mem hv
    rw [no,Submodule.mem_bot] at w
    exact w

/-- Excluding the sharp branch leaves the exact minimal true
pure ranks at any still hypothetical original width 18. -/
theorem actual_real_width_eighteen_minimum_pure_ranks
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) :
    WidthPureRank A 5=5 ∧ WidthPureRank A 6=6 := by
  have frame := actual_width_eighteen_frame strict ho
  rcases frame.pure_pairs with left|middle|right
  · exact left
  · exact (actual_real_sharp_width_eighteen_false strict ho middle.2).elim
  · exact (actual_real_sharp_width_eighteen_false strict ho right.2).elim

#print axioms actual_real_width_eighteen_minimum_pure_ranks
#print axioms actual_real_sharp_visible_false
#print axioms actual_real_sharp_width_eighteen_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
