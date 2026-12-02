module

public import RKSmallTapeDeterminants
public import RKActiveCubicTapeData

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Five exact minors in the dormant-root case -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open RKResearch.Certified.Arithmetic
open SmallTapeDeterminants IntegerBivariateTape

theorem inner_det_tape (i : Fin 5) :
    trim (det3With add sub mul (fun j => dormantMatrix (innerRows i j))) =
      trim (innerDets i) := by
  fin_cases i <;> decide +kernel

theorem inner_det_evaluation {R : Type*} [CommRing R] (x u : R) (i : Fin 5) :
    (Matrix.of fun j k => evaluate x u (dormantMatrix (innerRows i j) k)).det =
      evaluate x u (innerDets i) := by
  have h := congrArg (evaluate x u) (inner_det_tape i)
  simpa only [evaluate_trim, evaluate_det3With (evaluate x u) (evaluate_add x u)
    (evaluate_sub x u) (evaluate_mul x u)] using h

private theorem four_coefficients (i : Fin 5) :
    innerDets i = [coefficientRows i 0, coefficientRows i 1, coefficientRows i 2,
      coefficientRows i 3] := by
  fin_cases i <;> decide +kernel

theorem inner_evaluation_is_coefficient_sum {R : Type*} [CommRing R] (x u : R) (i : Fin 5) :
    evaluate x u (innerDets i) =
      ∑ j : Fin 4, IntegerTape.evaluate x (coefficientRows i j) * u ^ j.val := by
  rw [four_coefficients i, Fin.sum_univ_four]
  simp only [evaluate_cons, evaluate_nil, mul_zero, add_zero]
  norm_num <;> ring

#print axioms inner_det_tape
#print axioms inner_det_evaluation
#print axioms inner_evaluation_is_coefficient_sum

end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic
