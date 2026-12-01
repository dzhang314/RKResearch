module
public import ERK12WidthEighteenMinimumThreeUnitCubicCore
public import ERK12WidthEighteenMinimumThreeUnitLowQuarticExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual remaining real minimum three-unit chart has one
quartic head outside a pointwise h-silent, rank-three, paid
quartic core. This wrapper uses the exact paid four marks and
does not take a score or polynomial hypothesis. -/
theorem actual_real_minimum_three_unit_quartic_four
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A r U w) :
    r=2 ∧ finrank ℝ U=3 ∧ WidthPureRank A 4=4 ∧
      zeroSpace A 4=U⊔ℝ∙w ∧ w∈zeroSpace A 4 ∧ w∉U ∧
      (∀ v∈U,∀ i,quadraticSeed A b i*v i=0) ∧
      ∃ T : Finset ℝ,4≤T.card ∧
        ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧ reflectedClock A i=a := by
  obtain ⟨T,marks,active,core,cap⟩ := actual_real_minimum_three_unit_cubic_core strict ho f6 last D F three Head
  have lower := Head.lengthLower
  have exactTwo : r=2 := by
    by_contra no
    have eq : r=3 := by omega
    subst r
    exact actual_minimum_rank_three_four_marks_false strict ho f6 D F Head core T marks active
  subst r
  obtain ⟨rU,_,fork⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 Head core
  obtain ⟨f4,eq⟩ : WidthPureRank A 4=4 ∧ zeroSpace A 4=U⊔ℝ∙w := by
    rcases fork with small|large
    · have q : WidthPureRank A 4=3 := by
        change finrank ℝ (zeroSpace A 4)=3
        rw [small.1,rU]
      exact (actual_minimum_rank_two_four_marks_small_quartic_false strict ho f6 D F Head core q
        T marks active).elim
    · exact large
  have inside : U≤zeroSpace A 4 := by rw [eq]; exact le_sup_left
  have outside : w∉U := by
    intro wu
    have collapse : U⊔ℝ∙w=U := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr wu)
    change finrank ℝ (zeroSpace A 4)=4 at f4
    rw [eq,collapse,rU] at f4
    omega
  have w4 : w∈zeroSpace A 4 := by
    rw [eq]
    exact (show ℝ∙w ≤ U⊔ℝ∙w from le_sup_right) (Submodule.mem_span_singleton_self _)
  exact ⟨rfl,rU,f4,eq,w4,outside,actual_minimum_clock_stable_quartic_four_marks_silent
    strict ho f6 D F Head inside T marks active,T,marks,active⟩

#print axioms actual_real_minimum_three_unit_quartic_four

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
