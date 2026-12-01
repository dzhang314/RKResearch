module
public import ERK12WidthEighteenMinimumNonzeroCommonBudget
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The two physical rows at a repeated common root are
one h-active raw head read and one actual living zero head.
This does not prescribe which occurs first. -/
theorem actual_minimum_common_pair_raw_living
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {Q : ℝ[X]} (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    {i j : Fin 18} (iR : i∈minimumEightPrefixRows M) (jR : j∈minimumEightPrefixRows M)
    (ne : i≠j) (same : nodes A i=nodes A j) :
    (b i=0 ∧ w i≠0 ∧ b j≠0 ∧ w j=0) ∨ (b j=0 ∧ w j≠0 ∧ b i≠0 ∧ w i=0) := by
  let R := minimumEightPrefixRows M
  obtain ⟨_,root,_⟩ := flags.repeated i iR j jR ne same
  have i1 : nodes A i≠1 := by
    intro one
    rw [one] at root
    norm_num [originalLobattoClockD] at root
  have j1 : nodes A j≠1 := fun e=>i1 (same.trans e)
  have reads := flags.independent i iR j jR ne same
  have ext := (minimum_eight_prefix_rows_actual M).2
  have active (k : Fin 18) (kR : k∈R) (raw : b k=0) : minimumInternalH A b k≠0 := by
    obtain ⟨_,k0,outside⟩ := ext k kR
    refine minimum_internal_h_of_actual_raw k0 raw ?_
    intro silent
    exact outside ((M.covered k).mpr (Or.inl ((mem_minimumSilentRawSites k).mpr ⟨k0,raw,silent⟩)))
  have headNZ (k : Fin 18) (kR : k∈R) (raw : b k=0) : w k≠0 :=
    actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet (active k kR raw)
  have w6 := zeroSpace_mono A (by decide : 4≤6) w4
  by_cases bi : b i=0
  · by_cases bj : b j=0
    · exact (ne (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
        (active i iR bi) (active j jR bj) same)).elim
    · exact Or.inl ⟨bi,headNZ i iR bi,bj,F.pure_off_unit w6 bj j1⟩
  · by_cases bj : b j=0
    · exact Or.inr ⟨bj,headNZ j jR bj,bi,F.pure_off_unit w6 bi i1⟩
    · exact (reads ((F.pure_off_unit w6 bi i1).trans (F.pure_off_unit w6 bj j1).symm)).elim

#print axioms actual_minimum_common_pair_raw_living

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
