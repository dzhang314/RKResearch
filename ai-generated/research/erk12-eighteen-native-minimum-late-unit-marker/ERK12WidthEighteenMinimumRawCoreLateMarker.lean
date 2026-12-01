module
public import ERK12WidthEighteenMinimumPairCoreLateMarker
public import ERK12WidthEighteenMinimumUnitPairMassPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- All actual raw-core unit alternatives give a nonzero
ordinary compensated late marker. Uniform living amplitudes
use the clean peer and paid nonzero h on the dirty donor;
distinct amplitudes use the actual raw-matched quartic read. -/
theorem actual_minimum_three_unit_raw_core_late_marker
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U) (raw : ¬M.hasPair) :
    ∃ T : Fin 18→ℝ,MinimumLateUnitMarker A b T := by
  let h := quadraticSeed A b
  have coreRaw : U≤ghostSpace b := by
    rw [M.form,ite_eq_right raw,sup_bot_eq]
    exact minimum_silent_raw_score_space_le_ghost
  have silentThree : (minimumSilentRawSites A b).card=3 := by
    simpa only [ite_eq_right raw,add_zero] using M.count
  have three : (minimumLivingUnit A b).card=3 := by
    rw [M.peers]
    simp [M.distinct,ne_of_lt M.peerBefore,ne_of_lt M.otherBefore]
  have wt := actual_minimum_raw_core_terminal_head_nonzero last F Head coreRaw
  have w5 := zeroSpace_mono A (by decide : 4≤5) w4
  have w6 := zeroSpace_mono A (by decide : 4≤6) w4
  obtain ⟨p,q,pq,qt,peers⟩ := actual_minimum_three_unit_physical_peers last D three
  have pU : p∈minimumLivingUnit A b := by rw [peers]; simp
  have qU : q∈minimumLivingUnit A b := by rw [peers]; simp
  obtain ⟨bp,cp⟩ := (minimum_mem_living_unit p).mp pU
  obtain ⟨bq,cq⟩ := (minimum_mem_living_unit q).mp qU
  have fork := actual_minimum_three_unit_amplitude_fork strict ho f6 last D F pq qt peers w5 wt
  have liveHit (i : Fin 18) (lt : minimumLastFiveNonterminal i)
      (bi : b i≠0) (ci : nodes A i=1) : i=p∨i=q := by
    have iU := (minimum_mem_living_unit i).mpr ⟨bi,ci⟩
    rw [peers] at iU
    simp only [Finset.mem_insert,Finset.mem_singleton] at iU
    rcases iU with a|d|endHere
    · exact Or.inl a
    · exact Or.inr d
    · exact ((minimum_last_five_is_nonterminal P lt) endHere).elim
  have activeP (qz : w q=0) : h p≠0 := by
    intro silent
    apply actual_minimum_three_raw_axes_head_not_all_living_h_silent strict ho f6 F Head quiet w4 silentThree
    intro i bi
    by_cases unit : nodes A i=1
    · have here := (minimum_mem_living_unit i).mpr ⟨bi,unit⟩
      rw [peers] at here
      simp only [Finset.mem_insert,Finset.mem_singleton] at here
      rcases here with atP|atQ|atT
      · rw [atP,show quadraticSeed A b p=0 from silent,zero_mul]
      · rw [atQ,qz,mul_zero]
      · rw [atT,D.hTerminalZero,zero_mul]
    · rw [F.pure_off_unit w6 bi unit,mul_zero]
  have activeQ (pz : w p=0) : h q≠0 := by
    intro silent
    apply actual_minimum_three_raw_axes_head_not_all_living_h_silent strict ho f6 F Head quiet w4 silentThree
    intro i bi
    by_cases unit : nodes A i=1
    · have here := (minimum_mem_living_unit i).mpr ⟨bi,unit⟩
      rw [peers] at here
      simp only [Finset.mem_insert,Finset.mem_singleton] at here
      rcases here with atP|atQ|atT
      · rw [atP,pz,mul_zero]
      · rw [atQ,show quadraticSeed A b q=0 from silent,zero_mul]
      · rw [atT,D.hTerminalZero,zero_mul]
    · rw [F.pure_off_unit w6 bi unit,mul_zero]
  rcases actual_real_minimum_three_unit_late_candidate strict ho f6 last D F P Head quiet M with one|two
  · obtain ⟨i,late,ci,bi,hi⟩ := one
    have other : w i≠w t := by
      rcases liveHit i late bi ci with ip|iq
      · rw [ip] at hi ⊢
        rcases fork with equal|equal|dif
        · exact (activeP equal.2.1 hi).elim
        · rw [equal.2.1]
          exact Ne.symm wt
        · exact dif.2.2.2.1
      · rw [iq] at hi ⊢
        rcases fork with equal|equal|dif
        · rw [equal.2.1]
          exact Ne.symm wt
        · exact (activeQ equal.2.1 hi).elim
        · exact dif.2.2.2.2
    exact actual_minimum_late_silent_unit_marker ho last D F P w5 wt late.1 ci bi hi other
  obtain ⟨i,j,li,lj,ij,ci,cj,hi,hj⟩ := two
  have alive (k : Fin 18) (late : minimumLastFiveNonterminal k) (ck : nodes A k=1) (hk : h k≠0) :
      b k≠0 := by
    intro no
    exact actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F Head coreRaw quiet
      (minimum_internal_h_of_actual_raw (minimum_last_five_is_nonorigin late) no hk) ck
  have bi := alive i li ci hi
  have bj := alive j lj cj hj
  have union : minimumLastFiveNonterminal p ∧ minimumLastFiveNonterminal q ∧ h p≠0 ∧ h q≠0 := by
    rcases liveHit i li bi ci with ip|iq <;> rcases liveHit j lj bj cj with jp|jq
    · exact (ij (ip.trans jp.symm)).elim
    · exact ⟨ip ▸ li,jq ▸ lj,ip ▸ hi,jq ▸ hj⟩
    · exact ⟨jp ▸ lj,iq ▸ li,jp ▸ hj,iq ▸ hi⟩
    · exact (ij (iq.trans jq.symm)).elim
  obtain ⟨lp,lq,hp,hq⟩ := union
  have wedge : h q*b p*(w t-w p)-h p*b q*(w t-w q)≠0 := by
    rcases fork with equal|equal|dif
    · rw [equal.1,sub_self,mul_zero,zero_sub,equal.2.1,sub_zero,neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero hp bq) wt
    · rw [equal.1,sub_self,mul_zero,sub_zero,equal.2.1,sub_zero]
      exact mul_ne_zero (mul_ne_zero hq bp) wt
    · exact actual_minimum_nonuniform_unit_repeat_weight strict ho f6 D F (ne_of_lt pq) peers
        w4 dif.1 dif.2.2.2.1 dif.2.2.1 hp
  exact actual_minimum_late_repeated_unit_marker ho last D F P w5 wt lp.1 lq.1 cp cq wedge

#print axioms actual_minimum_three_unit_raw_core_late_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
