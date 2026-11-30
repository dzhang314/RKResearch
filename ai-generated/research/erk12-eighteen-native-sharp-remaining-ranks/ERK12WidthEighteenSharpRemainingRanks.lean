module
public import ERK12WidthEighteenUnitGrowthNoSpill
public import ERK12WidthEighteenDistinctNewtonExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The quintic pure rank is forced at actual width eighteen.
This excludes (f5,f6)=(6,7), not (5,6) or the remaining sharp branch. -/
theorem actual_width18_quintic_pure_rank_five
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) :
    WidthPureRank A 5=5 := by
  rcases (actual_width_eighteen_frame strict ho).pure_pairs with ⟨h,_⟩ | ⟨h,_⟩ | ⟨f5,f6⟩
  · exact h
  · exact h
  · exact (actual_sharp_noSpill_or_distinct_excluded strict ho f6
      (Or.inl (actual_width18_five_six_seven_enters_noSpill strict ho f5 f6))).elim

/-- Any surviving sharp sextic rank must have genuine living
spill and a literal pair of distinct physically living equal-clock
rows; the argument neither decides their clock nor their sign. -/
theorem actual_width18_sharp_requires_spill_and_live_peers
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    (¬ NoLivingSpill A b) ∧
      ∃ i j : Fin 18, i≠j ∧ b i≠0 ∧ b j≠0 ∧ reflectedClock A i=reflectedClock A j := by
  constructor
  · intro no
    exact actual_sharp_noSpill_or_distinct_excluded strict ho f6 (Or.inl no)
  · classical
    by_contra none
    apply actual_sharp_noSpill_or_distinct_excluded strict ho f6
    apply Or.inr
    intro i j bi bj eq
    by_contra ne
    exact none ⟨i,j,ne,bi,bj,eq⟩

#print axioms actual_width18_quintic_pure_rank_five
#print axioms actual_width18_sharp_requires_spill_and_live_peers

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
