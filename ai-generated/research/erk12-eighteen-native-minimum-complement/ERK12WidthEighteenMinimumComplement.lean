module
public import ERK12WidthEighteenMinimumDelayedVisibleRealFalse

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The four unresolved (pairwise disjoint) original-tableau strata,
after the sharp and minimum delayed-growing-visible exclusions.
The terminal test is at the actual last active coordinate. -/
def MinimumWidthEighteenComplement (A : Matrix (Fin 18) (Fin 18) ℝ)
    (b : Fin 18→ℝ) (t : Fin 18) : Prop :=
  firstSeed A b≠0 ∨
  (firstSeed A b=0 ∧ coordinate (K:=ℝ) t∈treeSpace A 6) ∨
  (firstSeed A b=0 ∧ coordinate (K:=ℝ) t∉treeSpace A 6 ∧
    ((zeroSpace A 5⊓ghostSpace b : Submodule ℝ (Fin 18→ℝ))=
      zeroSpace A 6⊓ghostSpace b ∨
        (WidthGhostRank A b 5<WidthGhostRank A b 6 ∧ zeroSpace A 6≤ghostSpace b)))

/-- Growing raw rank in the aligned delayed minimum branch
necessarily makes the entire actual sextic pure bank raw. -/
theorem actual_real_minimum_delayed_growth_is_entirely_raw
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0)
    (delayed : coordinate (K:=ℝ) t∉treeSpace A 6)
    (grow : WidthGhostRank A b 5<WidthGhostRank A b 6) :
    zeroSpace A 6≤ghostSpace b := by
  have hidden : (zeroSpace A 5).map (diag b)=⊥ := by
    by_contra visible
    exact actual_real_minimum_aligned_delayed_growing_visible_false
      strict ho f6 last first delayed grow visible
  have same := (actual_minimum_growing_raw_weighted_image strict ho f6 grow).2.1
  intro v hv
  have w : diag b v ∈ (zeroSpace A 6).map (diag b) := Submodule.mem_map_of_mem hv
  rw [same,hidden,Submodule.mem_bot] at w
  exact w

/-- Actual last-active dispatcher with no visibility or weight
hypothesis. It restricts the remaining chart; it does not exclude it. -/
theorem actual_real_minimum_width_eighteen_complement
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t) :
    MinimumWidthEighteenComplement A b t := by
  classical
  by_cases first : firstSeed A b=0
  · by_cases axis : coordinate (K:=ℝ) t∈treeSpace A 6
    · exact Or.inr (Or.inl ⟨first,axis⟩)
    · refine Or.inr (Or.inr ⟨first,axis,?_⟩)
      by_cases grow : WidthGhostRank A b 5<WidthGhostRank A b 6
      · exact Or.inr ⟨grow,actual_real_minimum_delayed_growth_is_entirely_raw
          strict ho f6 last first axis grow⟩
      · refine Or.inl (Submodule.eq_of_le_of_finrank_le ?_ ?_)
        · exact inf_le_inf (zeroSpace_mono A (by decide : 5≤6)) le_rfl
        · exact Nat.le_of_not_gt grow
  · exact Or.inl first

/-- The independent sharp-rank exclusion is the only additional
input to the rank-free complement. There is no assumption on the
last physical stage, the number of zero weights, or the raw
kernel. The current established sharp endpoint instantiates the
single supplied exclusion. -/
theorem actual_real_width_eighteen_remaining_branches_of_sharp
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (sharpExit : WidthPureRank A 6=7 → False) :
    WidthPureRank A 5=5 ∧ WidthPureRank A 6=6 ∧
      ∃ t : Fin 18, LastActive b t ∧ MinimumWidthEighteenComplement A b t := by
  have frame := actual_width_eighteen_frame strict ho
  have ranks : WidthPureRank A 5=5 ∧ WidthPureRank A 6=6 := by
    rcases frame.pure_pairs with low|sharp|upper
    · exact low
    · exact (sharpExit sharp.2).elim
    · exact (sharpExit upper.2).elim
  obtain ⟨t,last⟩ := exists_lastActive ho (by decide : 1≤12)
  exact ⟨ranks.1,ranks.2,t,last,actual_real_minimum_width_eighteen_complement
    strict ho ranks.2 last⟩

#print axioms actual_real_minimum_delayed_growth_is_entirely_raw
#print axioms actual_real_minimum_width_eighteen_complement
#print axioms actual_real_width_eighteen_remaining_branches_of_sharp

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
