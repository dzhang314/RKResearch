module
public import ERK12WidthEighteenCommonNonzeroQReal
public import ERK12WidthEighteenQZeroRankOneReal
public import ERK12WidthEighteenQZeroRankTwoReal
public import ERK12WidthEighteenQZeroRankThreeReal
public import ERK12WidthEighteenQZeroRankFourReal
public import ERK12WidthEighteenQZeroPentaReal

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- Real sharp all-raw exit: every retained cut, late spill, raw core,
one-head length and delayed numerator is earned from only the original
strict tableau and its true ordinary order and rank/mask premises. -/
theorem actual_real_sharp_all_raw_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b) : False := by
  obtain ⟨U,_,cut,C,keep,spill⟩ :=
    actual_sharp_all_raw_retained_late_spill strict ho f6 allRaw
  obtain ⟨η,_,_,_,late,_,_,_,_,_,_,_,line⟩ :=
    actual_sharp_all_raw_late_spill_pair strict ho f6 allRaw spill
  obtain ⟨r,w,r0,r5,rank,pure,head⟩ :=
    actual_sharp_one_head_over_exact_raw_core strict ho f6
  obtain ⟨g,core,Q,α,qD,num⟩ :=
    actual_all_raw_delayed_terminal_head_relation strict ho f6 allRaw line head
  have qd : Q.natDegree ≤ r := by
    by_cases z : Q=0
    · simp [z]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr qD)
  have eq0 := actual_real_sharp_all_raw_delayed_numerator_eq_zero
    strict ho f6 allRaw U C keep spill late line pure head rank core num qd r0
  have red : unitSixModel A=sharpNormalizedTerminal b+g+α • η := by
    simpa only [eq0,map_zero,add_zero] using num
  have cases : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases cases with H|H|H|H|H <;> subst r
  · exact actual_real_qzero_rank_one_false strict ho f6 allRaw U C keep spill late line head rank core red
  · exact actual_real_qzero_rank_two_false strict ho f6 allRaw U C keep spill late line pure head rank core red
  · exact actual_real_qzero_rank_three_false strict ho f6 allRaw U C keep spill late line pure head rank core red
  · exact actual_real_qzero_rank_four_false strict ho f6 allRaw U C keep late line pure head rank core red
  · exact actual_real_qzero_rank_five_false strict ho f6 allRaw U C keep late line pure head rank core red

#print axioms actual_real_sharp_all_raw_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
