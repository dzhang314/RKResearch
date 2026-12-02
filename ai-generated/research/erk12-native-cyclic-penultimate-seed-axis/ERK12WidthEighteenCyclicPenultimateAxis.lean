module

public import ERK12WidthEighteenCyclicFlag
public import ERK12WidthEighteenAffineTerminalContacts

@[expose] public section

/-! # A quiet physical penultimate coordinate aligns the cyclic tableau -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A vanishing first residual entry gives the actual grade-nine
coordinate axis in the cyclic chart, not just a sixth-grade axis. -/
theorem actual_minimum_cyclic_seed_null_axis_grade_nine
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {i : Fin 18} (quiet : firstSeed A b i=0) :
    coordinate (K:=K) i∈treeSpace A 9 := by
  have nonalign : firstSeed A b≠0 := fun z=>
    noEigen 0 (by rw [z,map_zero,smul_zero])
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonalign
  have F := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonalign noEigen escape).1
  apply coordinate_mem_of_annih_zero (treeSpace A 9) i
  intro r hr
  rw [←T.backOne,F 1 (by decide)] at hr
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hr
  simp only [weightedEval_apply,quiet,mul_zero]

/-- The original penultimate site alone aligns a cyclic candidate
when the first residual is zero there. No visible-mask, sign, or
ordinary weight-count premise is needed. -/
theorem actual_minimum_cyclic_penultimate_seed_null_aligns
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    (quiet : firstSeed A b penultimate18=0) :
    AlignedOrdinaryTwelveWidthEighteen K := by
  exact actual_width_eighteen_penultimate_axis_aligns strict ho
    (actual_minimum_cyclic_seed_null_axis_grade_nine strict ho f6 noEigen escape quiet)

/-- Without alignment, both actual terminal first-residual entries
are nonzero in the cyclic branch. Their clocks are not asserted
distinct. -/
theorem actual_minimum_cyclic_physical_last_two_residual_live
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    (no : ¬AlignedOrdinaryTwelveWidthEighteen K) :
    firstSeed A b penultimate18≠0 ∧ firstSeed A b (Fin.last 17)≠0 := by
  exact ⟨fun z=>no (actual_minimum_cyclic_penultimate_seed_null_aligns strict ho f6 noEigen escape z),
    (actual_width_eighteen_nonalignable_terminal_contacts strict ho no).2.1⟩

#print axioms actual_minimum_cyclic_seed_null_axis_grade_nine
#print axioms actual_minimum_cyclic_penultimate_seed_null_aligns
#print axioms actual_minimum_cyclic_physical_last_two_residual_live

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
