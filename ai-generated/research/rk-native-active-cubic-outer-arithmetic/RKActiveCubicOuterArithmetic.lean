module

public import RKSmallTapeDeterminants
public import RKActiveCubicTapeData

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two exact coefficient minors eliminate every nonzero dormant root -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open RKResearch.Certified.Arithmetic
open SmallTapeDeterminants IntegerTape

theorem outer_det_tape (i : Fin 2) :
    trim (det4With add sub mul (fun j => coefficientRows (headRows i j))) =
      trim (mul [0, 0, 1] (outerReduced i)) := by
  fin_cases i <;> decide +kernel

theorem outer_bezout_tape :
    trim (add (mul outerBezoutA (outerReduced 0)) (mul outerBezoutB (outerReduced 1))) =
      trim [outerBezoutConstant] := by decide +kernel

private theorem eval_x_square {R : Type*} [CommRing R] (x : R) :
    evaluate x [0, 0, 1] = x ^ 2 := by
  simp only [evaluate_cons, evaluate_nil, mul_zero, Int.cast_zero, Int.cast_one, add_zero,
    zero_add, mul_one, pow_two]

theorem outer_det_evaluation {R : Type*} [CommRing R] (x : R) (i : Fin 2) :
    (Matrix.of fun j k => evaluate x (coefficientRows (headRows i j) k)).det =
      x ^ 2 * evaluate x (outerReduced i) := by
  have h := congrArg (evaluate x) (outer_det_tape i)
  simpa only [evaluate_trim, evaluate_mul, eval_x_square,
    evaluate_det4With (evaluate x) (evaluate_add x) (evaluate_sub x) (evaluate_mul x)] using h

theorem outer_minors_cannot_both_vanish {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {x : R} (xn : x ≠ 0)
    (hz : ∀ i, (Matrix.of fun j k => evaluate x (coefficientRows (headRows i j) k)).det = 0) :
    False := by
  have ev (i : Fin 2) : evaluate x (outerReduced i) = 0 :=
    (mul_eq_zero.mp ((outer_det_evaluation x i).symm.trans (hz i))).resolve_left
      (pow_ne_zero 2 xn)
  have e := congrArg (evaluate x) outer_bezout_tape
  have h : (outerBezoutConstant : R) = 0 := by
    simpa only [evaluate_trim, evaluate_add, evaluate_mul, evaluate_constant, ev,
      mul_zero, add_zero] using e.symm
  exact Int.cast_ne_zero.mpr (by decide : outerBezoutConstant ≠ 0) h

#print axioms outer_det_tape
#print axioms outer_bezout_tape
#print axioms outer_minors_cannot_both_vanish

end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic
