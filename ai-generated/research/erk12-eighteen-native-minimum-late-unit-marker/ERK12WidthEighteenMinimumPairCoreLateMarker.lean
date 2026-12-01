module
public import ERK12WidthEighteenMinimumLateUnitMarkerLeaves
public import ERK12WidthEighteenMinimumVisibleQuarticTerminal

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

theorem minimum_last_five_is_nonorigin {i : Fin 18}
    (late : minimumLastFiveNonterminal i) : i≠0 := by
  intro e
  have h := late.1
  rw [e] at h
  exact (by decide : ¬ 12 ≤ (0:Fin 18).val) h

theorem minimum_last_five_is_nonterminal {t i : Fin 18} (P : MinimumProtectedAligned A b t)
    (late : minimumLastFiveNonterminal i) : i≠t := by
  intro e
  exact (ne_of_lt late.2) (e.trans P.lastPhysical)

theorem minimum_last_five_is_exterior {t i : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
    (M : MinimumThreeUnitPlacedMasks A b t U)
    (late : minimumLastFiveNonterminal i) : ¬live U i := by
  intro live
  have a := (M.early i (M.bank.coveredBeforeTerminal i late.2 live)).2
  have d := late.1
  omega

/-- In the uniform opposite-pair core, any surviving late
living unit candidate is the true clean third peer. Hence
its compensated mass survives in the silent or mixed case. -/
theorem actual_minimum_three_unit_pair_core_late_marker
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U) (pair : M.hasPair) :
    ∃ T : Fin 18→ℝ,MinimumLateUnitMarker A b T := by
  obtain ⟨u,u4,ut⟩ := actual_minimum_visible_quartic_has_terminal_read F Head inside w4
  have u5 := zeroSpace_mono A (by decide : 4≤5) u4
  have u6 := zeroSpace_mono A (by decide : 4≤6) u4
  have clean (i : Fin 18) (late : minimumLastFiveNonterminal i) (bi : b i≠0) (ci : nodes A i=1) :
      u i=0 := by
    have iU := (minimum_mem_living_unit i).mpr ⟨bi,ci⟩
    rw [M.peers] at iU
    simp only [Finset.mem_insert,Finset.mem_singleton] at iU
    rcases iU with peer|other|terminal
    · exact (minimum_last_five_is_exterior M late
        ((M.covered i).mpr (Or.inr ⟨pair,Or.inl peer⟩))).elim
    · rw [other]
      exact (M.pairRead pair u u6).2
    · exact ((minimum_last_five_is_nonterminal P late) terminal).elim
  rcases actual_real_minimum_three_unit_late_candidate strict ho f6 last D F P Head quiet M with s|r
  · obtain ⟨i,late,ci,bi,hi⟩ := s
    have other : u i≠u t := by rw [clean i late bi ci]; exact Ne.symm ut
    exact actual_minimum_late_silent_unit_marker ho last D F P u5 ut late.1 ci bi hi other
  obtain ⟨i,j,li,lj,ij,ci,cj,hi,hj⟩ := r
  have pairMarker : quadraticSeed A b j*b i*(u t-u i)-quadraticSeed A b i*b j*(u t-u j)≠0 := by
    by_cases bi : b i=0
    · by_cases bj : b j=0
      · exact (ij (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
          (minimum_internal_h_of_actual_raw (minimum_last_five_is_nonorigin li) bi hi)
          (minimum_internal_h_of_actual_raw (minimum_last_five_is_nonorigin lj) bj hj)
          (ci.trans cj.symm))).elim
      · rw [bi,mul_zero,zero_mul,zero_sub,clean j lj bj cj,sub_zero,neg_ne_zero]
        exact mul_ne_zero (mul_ne_zero hi bj) ut
    · by_cases bj : b j=0
      · rw [bj,mul_zero,zero_mul,sub_zero,clean i li bi ci,sub_zero]
        exact mul_ne_zero (mul_ne_zero hj bi) ut
      · have both (k : Fin 18) (late : minimumLastFiveNonterminal k) (bk : b k≠0) (ck : nodes A k=1) :
            k=M.other := by
          have mem := (minimum_mem_living_unit k).mpr ⟨bk,ck⟩
          rw [M.peers] at mem
          simp only [Finset.mem_insert,Finset.mem_singleton] at mem
          rcases mem with m|m|m
          · exact (minimum_last_five_is_exterior M late
              ((M.covered k).mpr (Or.inr ⟨pair,Or.inl m⟩))).elim
          · exact m
          · exact ((minimum_last_five_is_nonterminal P late) m).elim
        exact (ij ((both i li bi ci).trans (both j lj bj cj).symm)).elim
  exact actual_minimum_late_repeated_unit_marker ho last D F P u5 ut li.1 lj.1 ci cj pairMarker

#print axioms actual_minimum_three_unit_pair_core_late_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
