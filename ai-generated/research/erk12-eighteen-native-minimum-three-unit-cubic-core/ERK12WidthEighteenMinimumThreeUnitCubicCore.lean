module
public import ERK12WidthEighteenMinimumThreeUnitFourActives
public import ERK12WidthEighteenRealLobattoOmittedPrimitive
public import ERK12WidthEighteenMinimumCubicCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Exact real, original width eighteen. In the minimum delayed
visible growing three-unit chart, the untouched strict physical
tableau has four actual living off-unit h-marks; hence F3 is
inside its original core and the head length is at most three. -/
theorem actual_real_minimum_three_unit_cubic_core
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A r U w) :
    ∃ T : Finset ℝ,4≤T.card ∧
      (∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧ reflectedClock A i=a) ∧
      zeroSpace A 3≤U ∧ r≤3 := by
  have law : ReflectedLobattoOmittedPrimitiveLaw ℝ := real_lobatto_reflected_omitted_primitive
  obtain ⟨T,four,hits⟩ := actual_minimum_three_unit_four_offunit_marks_of_law strict ho f6 last D F three law
  obtain ⟨cub,cap⟩ := actual_minimum_four_off_unit_marks_force_cubic_core strict ho D F Head T four hits
  exact ⟨T,four,hits,cub,cap⟩

#print axioms actual_real_minimum_three_unit_cubic_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
