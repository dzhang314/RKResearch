module
public import ERK12WidthEighteenMinimumLiveOriginSevenScores
public import ERK12WidthEighteenMinimumLiteralNewtonExit
public import ERK12WidthEighteenMinimumRankTwoSmallQuartic
public import ERK12WidthEighteenMinimumCubicCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- The native live-origin two-unit endpoint once at least four
off-unit living h-marks are known. No Gaussian premise is carried
over from the separate lost-origin chart. The original live zero
and living-clock injectivity supply the needed chronology. -/
theorem actual_minimum_live_origin_two_unit_four_marks_false
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0)
    (two : (minimumLivingUnit A b).card=2)
    (T : Finset K) (four : 4≤ T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : False := by
  let S := minimumLivingOffUnit A b
  obtain ⟨seven,_,_,inj⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  have roles (i : Fin 18) (iS : i∈S) : b i≠0 ∨ i=0 :=
    Or.inl ((minimum_mem_living_off_unit i).mp iS).1
  have off (i : Fin 18) (iS : i∈S) : nodes A i≠1 :=
    ((minimum_mem_living_off_unit i).mp iS).2
  obtain ⟨r,U,w,Head⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨core,small⟩ := actual_minimum_four_off_unit_marks_force_cubic_core strict ho D F Head T four active
  have r₂ : r=2 := by
    by_contra no
    have len := Head.lengthLower
    have r₃ : r=3 := by omega
    exact actual_minimum_rank_three_seven_scores_false strict ho f6 D F (r₃ ▸ Head) core
      S seven inj roles off T four active
  subst r
  obtain ⟨dU,_,fork⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 Head core
  have split : zeroSpace A 4=U⊔K∙w := by
    rcases fork with small|large
    · have f3 : WidthPureRank A 4=3 := by
        change finrank K (zeroSpace A 4)=3
        rw [small.1,dU]
      exact (actual_minimum_rank_two_small_quartic_false strict ho f6 D F Head core f3
        S seven inj roles off T four active).elim
    · exact large.2
  have inside : U≤ zeroSpace A 4 := le_sup_left.trans split.ge
  have quartic : w∈zeroSpace A 4 :=
    (show K∙w≤ zeroSpace A 4 from le_sup_right.trans split.ge) (Submodule.mem_span_singleton_self _)
  have quiet := actual_minimum_seven_scores_core_silent strict ho f6 D F S seven inj roles off
    T four active inside Head.stable
  have P := actual_minimum_protected_aligned strict ho last D
  obtain ⟨j,earlier,bj,cj,peers,_,read,shape⟩ :=
    actual_minimum_rank_two_two_unit_core_masks strict ho last D F two Head quiet
  have readEq : ∀ u∈U,u t=u j :=
    fun u hu=>read u (zeroSpace_mono A (by decide : 5≤ 6) (Head.inside hu))
  have finish (pair : Prop)
      (form : U=scoreSpace K (minimumSilentRawSites A b)⊔
        (if pair then K∙minimumUnitPairMask K j t else ⊥))
      (count : (minimumSilentRawSites A b).card+(if pair then 1 else 0)=3) : False := by
    obtain ⟨bank,covered⟩ := actual_minimum_concrete_uniform_mask_bank strict ho last D P earlier bj cj
      pair form count readEq
    have rawCore (notPair : ¬pair) : U≤ ghostSpace b := by
      rw [form,ite_eq_right notPair,sup_bot_eq]
      exact minimum_silent_raw_score_space_le_ghost
    have heads := actual_minimum_two_unit_exterior_heads_injective strict ho f6 last D F P peers Head
      quartic quiet pair rawCore covered
    have dormant := actual_minimum_live_origin_exterior_dormant_zero strict ho f6 D F origin Head quiet
      (fun i raw => (covered i).mpr (Or.inl raw))
    have placed := actual_minimum_three_mask_sources_early strict Head inside bank heads dormant
    have dense := actual_minimum_lost_origin_late_geometry_of_masks strict ho f6 last D F P peers Head
      split quiet pair form count bank covered placed
    exact actual_minimum_literal_distinct_active_false strict ho f6 D P F dense
  rcases shape with ⟨raw,three⟩|⟨paired,twoRaw⟩
  · exact finish False (by simpa using raw) (by simpa using three)
  · exact finish True (by simpa using paired) (by simp;omega)

#print axioms actual_minimum_live_origin_two_unit_four_marks_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
