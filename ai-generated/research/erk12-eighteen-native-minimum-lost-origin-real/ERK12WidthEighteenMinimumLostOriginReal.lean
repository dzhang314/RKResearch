module
public import ERK12WidthEighteenMinimumLiteralNewtonExit
public import ERK12WidthEighteenMinimumLostOriginQuarticFour

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Full actual lost-origin exit for the aligned growing visible
minimum branch. Six Gaussian nonunit reads force the small
quiet core, which can use only its three early literal masks.
No unverified finite root selection or shortened-order premise
is present in this final join. -/
theorem actual_real_minimum_delayed_visible_lost_origin_false
    (strict : ∀ i k,i≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (lost : b 0=0) : False := by
  have P := actual_minimum_protected_aligned strict ho last D
  obtain ⟨U,w,Head,_,_,split,quiet,two⟩ :=
    actual_real_minimum_lost_origin_quartic_four strict ho f6 last D F lost
  obtain ⟨j,early,bj,cj,peers,_,read,shape⟩ :=
    actual_minimum_rank_two_two_unit_core_masks strict ho last D F two Head quiet
  have readEq : ∀ u∈U,u t=u j :=
    fun u hu=>read u (zeroSpace_mono A (by decide : 5≤ 6) (Head.inside hu))
  have finish (pair : Prop)
      (form : U=scoreSpace ℝ (minimumSilentRawSites A b)⊔
        (if pair then ℝ∙minimumUnitPairMask ℝ j t else ⊥))
      (count : (minimumSilentRawSites A b).card+(if pair then 1 else 0)=3) : False := by
    obtain ⟨bank,covered,placed⟩ := actual_minimum_lost_origin_two_unit_masks_early strict ho f6 last D F P
      lost early bj cj peers Head split quiet pair form count readEq
    have dense := actual_minimum_lost_origin_late_geometry_of_masks strict ho f6 last D F P peers Head
      split quiet pair form count bank covered placed
    exact actual_minimum_literal_distinct_active_false strict ho f6 D P F dense
  rcases shape with ⟨raw,three⟩|⟨paired,two⟩
  · exact finish False (by simpa using raw) (by simpa using three)
  · exact finish True (by simpa using paired) (by simp;omega)

/-- Direct boundary in original tableau hypotheses. The declared
growth and visibility concerns the actual F5/F6 ghost and weighted
flags, not a separate model fitted to five chosen stages. -/
theorem actual_real_minimum_aligned_delayed_growing_visible_origin_live
    (strict : ∀ i k,i≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0)
    (outside : coordinate (K:=ℝ) t∉treeSpace A 6)
    (grow : WidthGhostRank A b 5< WidthGhostRank A b 6)
    (visible : (zeroSpace A 5).map (diag b)≠⊥) :
    b 0≠0 := by
  have D := actual_minimum_aligned_delayed strict ho f6 last first outside
  have F := actual_minimum_delayed_visible_growth strict ho f6 D grow visible
  exact actual_real_minimum_delayed_visible_lost_origin_false strict ho f6 last D F

#print axioms actual_real_minimum_delayed_visible_lost_origin_false
#print axioms actual_real_minimum_aligned_delayed_growing_visible_origin_live

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
