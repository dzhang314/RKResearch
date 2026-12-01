module
public import ERK12WidthEighteenMinimumLostOriginRankTwo
public import ERK12WidthEighteenMinimumRankTwoSmallQuartic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical

noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- All original geometric/real premises for the sole remaining
two-unit minimum lost-origin shape. No F4 rank or head length is
assumed, nor any root assignment by physical chronological order. -/
theorem actual_real_minimum_lost_origin_quartic_four
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) :
    ∃ U : Submodule ℝ (Fin 18→ℝ), ∃ w : Fin 18→ℝ,
      MinimumLiveHead A 2 U w ∧ zeroSpace A 3≤U ∧ WidthPureRank A 4=4 ∧
      zeroSpace A 4=U⊔ℝ∙w ∧
      (∀ u∈U,∀ i,quadraticSeed A b i*u i=0) ∧ (minimumLivingUnit A b).card=2 := by
  obtain ⟨r,U,w,head⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨two,core⟩ := actual_real_minimum_lost_origin_head_length_two strict ho f6 last D F lost head
  subst r
  obtain ⟨S,seven,inj,scores,off⟩ := actual_minimum_lost_origin_has_seven_scores strict ho f6 last D F lost
  obtain ⟨T,four,active⟩ := actual_lost_origin_four_living_h_sites_of_omitted_law strict ho f6 last D F lost
    real_legendre_six_omitted_primitive
  obtain ⟨dU,_,fork⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 head core
  have needed : WidthPureRank A 4=4 ∧ zeroSpace A 4=U⊔ℝ∙w := by
    rcases fork with small|large
    · have f3 : WidthPureRank A 4=3 := by
        change finrank ℝ (zeroSpace A 4)=3
        rw [small.1,dU]
      exact (actual_minimum_rank_two_small_quartic_false strict ho f6 D F head core f3
        S seven inj scores off T four active).elim
    · exact large
  have inside : U≤zeroSpace A 4 := le_sup_left.trans needed.2.ge
  have quiet := actual_minimum_seven_scores_core_silent strict ho f6 D F S seven inj scores off
    T four active inside head.stable
  have units : (minimumLivingUnit A b).card=2 := by
    rcases (actual_minimum_delayed_visible_living_census strict ho f6 last D F).2 with raw|live
    · exact raw.2.2
    · exact (live.1 lost).elim
  exact ⟨U,w,head,core,needed.1,needed.2,quiet,units⟩

#print axioms actual_real_minimum_lost_origin_quartic_four

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
