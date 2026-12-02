module

public import RKSmallTapeDeterminants
public import RKActiveCubicTapeData

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Two exact minors eliminate a root of the cubic quotient -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open RKResearch.Certified.Arithmetic
open SmallTapeDeterminants IntegerTape

theorem head_det_tape (i : Fin 2) :
    trim (det4With add sub mul (fun j => headMatrix (headRows i j))) =
      trim (headDets i) := by
  fin_cases i <;> decide +kernel

theorem head_bezout_tape :
    trim (add (mul headBezoutA (headDets 0)) (mul headBezoutB (headDets 1))) =
      trim [headBezoutConstant] := by decide +kernel

theorem head_det_evaluation {R : Type*} [CommRing R] (x : R) (i : Fin 2) :
    (Matrix.of fun j k => evaluate x (headMatrix (headRows i j) k)).det =
      evaluate x (headDets i) := by
  have h := congrArg (evaluate x) (head_det_tape i)
  simpa only [evaluate_trim, evaluate_det4With (evaluate x) (evaluate_add x)
    (evaluate_sub x) (evaluate_mul x)] using h

theorem head_minors_cannot_both_vanish {R : Type*} [CommRing R] [CharZero R] {x : R}
    (hz : ∀ i, (Matrix.of fun j k => evaluate x (headMatrix (headRows i j) k)).det = 0) :
    False := by
  have e := congrArg (evaluate x) head_bezout_tape
  have h0 := (head_det_evaluation x 0).symm.trans (hz 0)
  have h1 := (head_det_evaluation x 1).symm.trans (hz 1)
  have h : (headBezoutConstant : R) = 0 := by
    simpa only [evaluate_trim, evaluate_add, evaluate_mul, evaluate_constant, h0, h1,
      mul_zero, add_zero] using e.symm
  exact Int.cast_ne_zero.mpr (by decide : headBezoutConstant ≠ 0) h

#print axioms head_det_tape
#print axioms head_bezout_tape
#print axioms head_minors_cannot_both_vanish

end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic
