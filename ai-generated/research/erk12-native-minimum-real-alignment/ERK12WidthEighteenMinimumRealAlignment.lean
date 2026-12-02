module

public import ERK12WidthEighteenCyclicRealClosure
public import ERK12WidthEighteenInvariantMinimumAlignment
public import ERK12WidthEighteenEigenLiteralAlignment

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Same-width alignment for real minimum-sextic candidates -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

private theorem reflected_diag_apply (v : Fin 18 → ℝ) :
    diag (reflectedClock A) v = v - diag (nodes A) v := by
  ext i
  change (1 - nodes A i) * v i = v i - nodes A i * v i
  ring

/-- Every real minimum-sextic width-eighteen candidate yields an
aligned candidate at the same width and ordinary order. This uses the
ordinary order-eleven width-sixteen exclusion as an explicit input,
and does not assert exclusion of the resulting aligned candidate. -/
theorem actual_minimum_real_width_eighteen_aligns
    (floor : OrdinaryElevenNoWidthSixteen ℝ)
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) : AlignedOrdinaryTwelveWidthEighteen ℝ := by
  by_cases align : firstSeed A b = 0
  · exact ⟨A,b,strict,ho,align⟩
  let B := annih (treeSpace A 9)
  by_cases stable : B.map (diag (nodes A)) ≤ B
  · exact actual_minimum_invariant_width_eighteen_aligns floor strict ho f6 stable
  by_cases eigen : ∃ a : ℝ, diag (nodes A) (firstSeed A b) = a • firstSeed A b
  · obtain ⟨a,h⟩ := eigen
    exact actual_minimum_noninvariant_eigen_width_eighteen_aligns floor strict ho f6 stable h
  apply False.elim
  have noEigen (a : ℝ) :
      diag (reflectedClock A) (firstSeed A b) ≠ a • firstSeed A b := by
    intro e
    apply eigen
    refine ⟨1-a,?_⟩
    rw [reflected_diag_apply] at e
    rw [sub_smul, one_smul, ← e]
    abel
  have eq := (actual_minimum_nonaligned_clock_tight strict ho f6 align).backOne
  have escape : ¬(back A b 1).map (diag (reflectedClock A)) ≤ back A b 1 := by
    rw [eq]
    intro stableReflected
    apply stable
    rintro _ ⟨v,hv,rfl⟩
    have hv' : diag (reflectedClock A) v ∈ B :=
      stableReflected (Submodule.mem_map_of_mem hv)
    have e : diag (nodes A) v = v - diag (reflectedClock A) v := by
      rw [reflected_diag_apply]
      abel
    rw [e]
    exact B.sub_mem hv hv'
  exact actual_real_width_eighteen_minimum_cyclic_false strict ho f6 align noEigen escape

#print axioms actual_minimum_real_width_eighteen_aligns

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
