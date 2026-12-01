module
public import ERK12WidthEighteenMinimumNonzeroQReal
public import ERK12WidthEighteenMinimumQZeroRealExit
public import ERK12WidthEighteenMinimumLiveTwoActual

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- No original real minimum aligned delayed tableau with
strictly growing raw rank and a visible quintic can have
ordinary order twelve at width eighteen. Both delayed numerator
strata are excluded; placement, unit mass and the quartic head
are conclusions, not assumptions in this endpoint. -/
theorem actual_real_minimum_delayed_visible_growth_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) : False := by
  obtain ⟨_,_,three⟩ := actual_real_minimum_delayed_visible_three_unit_census strict ho f6 last D F
  obtain ⟨r,U,w,Head⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨r2,_,_,quartic,w4,_,quiet,_⟩ :=
    actual_real_minimum_three_unit_quartic_four strict ho f6 last D F three Head
  subst r
  have inside : U≤zeroSpace A 4 := by rw [quartic]; exact le_sup_left
  have prot := actual_minimum_protected_aligned strict ho last D
  obtain ⟨M⟩ := actual_real_minimum_three_unit_placed_masks strict ho f6 last D F prot
    three Head inside w4 quiet
  obtain ⟨T,g,Q,mark,gU,qd,qn,rel⟩ := actual_real_minimum_nonzero_late_numerator strict ho
    f6 last D F prot Head inside w4 quiet M
  exact actual_real_minimum_nonzero_numerator_false strict ho f6 last D F prot Head inside
    w4 quiet M mark gU rel qn qd

/-- Original tableau formulation of the guarded rank-six chart:
literal first seed zero, terminal axis absent from the true sixth
bank, growing actual raw rank and nontrivial quintic living image.
This is not the unrestricted real width-eighteen exclusion. -/
theorem actual_real_minimum_aligned_delayed_growing_visible_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0)
    (outside : coordinate (K:=ℝ) t∉treeSpace A 6)
    (grow : WidthGhostRank A b 5<WidthGhostRank A b 6)
    (visible : (zeroSpace A 5).map (diag b)≠⊥) :
    False := by
  have D := actual_minimum_aligned_delayed strict ho f6 last first outside
  have F := actual_minimum_delayed_visible_growth strict ho f6 D grow visible
  exact actual_real_minimum_delayed_visible_growth_false strict ho f6 last D F

#print axioms actual_real_minimum_delayed_visible_growth_false
#print axioms actual_real_minimum_aligned_delayed_growing_visible_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
