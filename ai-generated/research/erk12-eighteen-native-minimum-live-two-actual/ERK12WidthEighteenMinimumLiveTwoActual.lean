module
public import ERK12WeightXCubicOmittedLaw
public import ERK12WidthEighteenMinimumLostOriginReal

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint
open scoped Matrix
noncomputable section

/-- No actual live-origin two-unit method survives in the stated
minimum growing visible branch. The scalar proof is ordinary
kernel-checked arithmetic, not a supplied external premise. -/
theorem actual_minimum_live_two_false
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0)
    (two : (minimumLivingUnit A b).card=2) : False :=
  actual_minimum_live_two_false_of_weight_x_cubic_omitted strict ho f6 last D F origin two
    minimum_weight_x_cubic_omitted_law

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual real aligned/delayed growing visible minimum branch
now has exactly three original living unit peers, six living
off-unit scores, and the original origin is living. The three-unit
minimum chart is not excluded by this result. -/
theorem actual_real_minimum_delayed_visible_three_unit_census
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) :
    b 0≠0 ∧ (minimumLivingOffUnit A b).card=6 ∧ (minimumLivingUnit A b).card=3 := by
  have origin : b 0≠0 := actual_real_minimum_delayed_visible_lost_origin_false strict ho f6 last D F
  have cases := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).2
  refine ⟨origin,?_⟩
  rcases cases with ⟨lost,_,_⟩|⟨_,small|big⟩
  · exact (origin lost).elim
  · exact small
  · exact (actual_minimum_live_two_false strict ho f6 last D F origin big.2).elim

theorem actual_real_minimum_aligned_delayed_growing_visible_three_unit
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0)
    (outside : coordinate (K:=ℝ) t∉treeSpace A 6)
    (grow : WidthGhostRank A b 5< WidthGhostRank A b 6)
    (visible : (zeroSpace A 5).map (diag b)≠⊥) :
    b 0≠0 ∧ (minimumLivingOffUnit A b).card=6 ∧ (minimumLivingUnit A b).card=3 := by
  have D := actual_minimum_aligned_delayed strict ho f6 last first outside
  have F := actual_minimum_delayed_visible_growth strict ho f6 D grow visible
  exact actual_real_minimum_delayed_visible_three_unit_census strict ho f6 last D F

#print axioms actual_minimum_live_two_false
#print axioms actual_real_minimum_aligned_delayed_growing_visible_three_unit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
