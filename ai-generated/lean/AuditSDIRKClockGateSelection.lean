module

import RKCert.ReviewedNative.SampleClockGateSelection
import Mathlib.Tactic.NormNum

open MvPolynomial RKResearch.Certified.SampleClockGates

/-- Literal rational use: two negative, different clocks avoid a
fixed site and both polynomial gates on the same negative grid. -/
private theorem rational_two_clock_gates :
    ∃ x y : ℚ, x < 0 ∧ y < 0 ∧ x ≠ y ∧ x ≠ -1 ∧ y ≠ -1 ∧ x+y ≠ -3 ∧ x*y ≠ 2 := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ := fun t =>
    if t=0 then X 0+X 1-C (-3) else X 0*X 1-C 2
  have nz (t : Fin 2) : P t ≠ 0 := by
    intro z
    have ev := congrArg (eval (fun _ : Fin 2 => (0 : ℚ))) z
    by_cases q : t=0 <;> norm_num [P,q] at ev
  obtain ⟨N,x,neg,dist,exclude,law⟩ :=
    exists_negative_rational_grid_avoiding P nz {-1}
  refine ⟨x 0,x 1,negative_of_mem_grid (neg 0),negative_of_mem_grid (neg 1),
    fun eq => (by decide : (0 : Fin 2) ≠ 1) (dist eq), ?_, ?_, ?_, ?_⟩
  · simpa using exclude 0
  · simpa using exclude 1
  · simpa only [P, ite_true, map_add, map_sub, eval_X, eval_C, sub_ne_zero] using law 0
  · have ne : (1 : Fin 2) ≠ 0 := by decide
    simpa only [P, ne, ite_false, map_mul, map_sub, eval_X, eval_C, sub_ne_zero] using law 1

#check @exists_clock_choices_on_box
#check @exists_clock_choices_of_card
#check @exists_negative_rational_grid_avoiding
#check @rational_two_clock_gates

#print axioms exists_clock_choices_on_box
#print axioms exists_clock_choices_of_card
#print axioms negativeGrid_card
#print axioms exists_negative_rational_grid_avoiding
#print axioms rational_two_clock_gates
