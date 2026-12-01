module
public import ERK12WidthEighteenMinimumThreeUnitPlacedMasks
public import ERK12WidthEighteenMinimumLiteralNewtonExit
public import ERK12WidthEighteenMinimumLateNonunitFilters

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

def minimumLastFiveNonterminal (i : Fin 18) : Prop := 12 ≤ i.val ∧ i < Fin.last 17

/-- In the surviving original three-unit chart the last five
literal nonterminal slots include either a silent living unit
row, or an h-active repeated unit pair. Mixed repeated nonunit
rows are killed by the paid fourth tap, not mere clock counting. -/
theorem actual_real_minimum_three_unit_late_candidate
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U) :
    (∃ i,minimumLastFiveNonterminal i ∧ nodes A i=1 ∧ b i≠0 ∧ quadraticSeed A b i=0) ∨
    ∃ i j,minimumLastFiveNonterminal i ∧ minimumLastFiveNonterminal j ∧ i≠j ∧
      nodes A i=1 ∧ nodes A j=1 ∧ quadraticSeed A b i≠0 ∧ quadraticSeed A b j≠0 := by
  have noCore (i : Fin 18) (late : minimumLastFiveNonterminal i) : ¬live U i := by
    intro alive
    have a := (M.early i (M.bank.coveredBeforeTerminal i late.2 alive)).2
    have z := late.1
    omega
  have rawNZ (i : Fin 18) (late : minimumLastFiveNonterminal i) (raw : b i=0) :
      quadraticSeed A b i≠0 := by
    intro gone
    have notZero : i≠0 := by
      intro e
      have a := late.1
      rw [e] at a
      exact (by decide : ¬ 12 ≤ (0:Fin 18).val) a
    exact noCore i late ((M.covered i).mpr (Or.inl ((mem_minimumSilentRawSites i).mpr ⟨notZero,raw,gone⟩)))
  by_cases silent : ∃ i,minimumLastFiveNonterminal i∧quadraticSeed A b i=0
  · obtain ⟨i,late,zero⟩ := silent
    have bi : b i≠0 := fun gone=>rawNZ i late gone zero
    have unit : nodes A i=1 := by
      by_contra off
      exact actual_minimum_late_living_nonunit_h_ne_zero strict ho P F late.1 bi off zero
    exact Or.inl ⟨i,late,unit,bi,zero⟩
  have act (i : Fin 18) (late : minimumLastFiveNonterminal i) : quadraticSeed A b i≠0 :=
    fun h=>silent ⟨i,late,h⟩
  have inj := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).1
  by_cases some : ∃ i j,minimumLastFiveNonterminal i∧minimumLastFiveNonterminal j∧i≠j∧nodes A i=nodes A j
  · obtain ⟨i,j,ih,jh,ij,tie⟩ := some
    have unit : nodes A i=1 := by
      by_contra offi
      have offj : nodes A j≠1 := fun e=>offi (tie.trans e)
      by_cases bi : b i=0
      · by_cases bj : b j=0
        · have i0 : i≠0 := by
            intro e; have a:=ih.1; rw [e] at a; exact (by decide : ¬ 12 ≤ (0:Fin 18).val) a
          have j0 : j≠0 := by
            intro e; have a:=jh.1; rw [e] at a; exact (by decide : ¬ 12 ≤ (0:Fin 18).val) a
          exact ij (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
            (minimum_internal_h_of_actual_raw i0 bi (act i ih))
            (minimum_internal_h_of_actual_raw j0 bj (act j jh)) tie)
        · exact actual_minimum_late_nonunit_mixed_pair_false strict ho P F jh.1 ih.1 bj bi offj tie.symm (act i ih)
      · by_cases bj : b j=0
        · exact actual_minimum_late_nonunit_mixed_pair_false strict ho P F ih.1 jh.1 bi bj offi tie (act j jh)
        · exact ij (inj ((minimum_mem_living_off_unit i).mpr ⟨bi,offi⟩)
            ((minimum_mem_living_off_unit j).mpr ⟨bj,offj⟩) tie)
    exact Or.inr ⟨i,j,ih,jh,ij,unit,tie.symm.trans unit,act i ih,act j jh⟩
  have g : MinimumLiteralLateGeometry A b := by
    refine ⟨fun i li pi=>act i ⟨li,pi⟩,?_⟩
    intro i ih j jh eq
    by_contra ij
    have c : nodes A i=nodes A j := by
      change (1:ℝ)-nodes A i=1-nodes A j at eq
      exact sub_right_injective eq
    exact some ⟨i,j,ih,jh,ij,c⟩
  exact (actual_minimum_literal_distinct_active_false strict ho f6 D P F g).elim

#print axioms actual_real_minimum_three_unit_late_candidate

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
