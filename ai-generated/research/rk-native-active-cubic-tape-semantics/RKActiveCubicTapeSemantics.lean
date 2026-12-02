module

public import RKActiveCubicTapeData
public import RKTwoEndedForwardCubicShape

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The active cubic determinant data are exact formal moment matrices -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open Polynomial RKResearch.Certified.Arithmetic

variable {K : Type*} [Field K] [CharZero K]

theorem head_matrix_moment (x : K) (i : Fin 5) (j : Fin 4) :
    IntegerTape.evaluate x (headMatrix i j) =
      (headScale : K) *
        (primitive (X ^ (1 + i.val) *
          (twoEndedForwardCubic x (-(2/7 : K) * x) * X ^ j.val))).eval 1 := by
  have e : (X : K[X]) ^ (1 + i.val) *
        (twoEndedForwardCubic x (-(2/7 : K) * x) * X ^ j.val) =
      X ^ (1 + i.val + j.val) * twoEndedForwardCubic x (-(2/7 : K) * x) := by
    simp only [pow_add, pow_one]
    ring
  rw [e]
  simp only [twoEndedForwardCubic, mul_add, map_add, eval_add, X_pow_mul_monomial,
    primitive_monomial, eval_monomial, one_pow, mul_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [headMatrix, headScale, IntegerTape.evaluate] <;> ring

theorem dormant_matrix_moment (x u : K) (i : Fin 5) (j : Fin 3) :
    IntegerBivariateTape.evaluate x u (dormantMatrix i j) =
      (dormantScale : K) *
        (primitive (X ^ (1 + i.val) *
          ((twoEndedForwardCubic x u * (X - C x)) * X ^ j.val))).eval 1 := by
  have e : (X : K[X]) ^ (1 + i.val) *
        ((twoEndedForwardCubic x u * (X - C x)) * X ^ j.val) =
      (X ^ (1 + i.val + j.val + 1) * twoEndedForwardCubic x u) -
        C x * (X ^ (1 + i.val + j.val) * twoEndedForwardCubic x u) := by
    simp only [pow_add, pow_one]
    ring
  rw [e, map_sub, eval_sub, ← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul]
  simp only [twoEndedForwardCubic, mul_add, map_add, eval_add, X_pow_mul_monomial,
    primitive_monomial, eval_monomial, one_pow, mul_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [dormantMatrix, dormantScale, IntegerBivariateTape.evaluate,
      IntegerTape.evaluate] <;> ring

theorem forward_cubic_eval_at_first_clock (x u : K) :
    (twoEndedForwardCubic x u).eval x = x ^ 2 * ((7*u+2*x)/70) := by
  simp only [twoEndedForwardCubic, eval_add, eval_monomial, pow_zero, pow_one,
    one_mul, mul_one]
  ring

#print axioms head_matrix_moment
#print axioms dormant_matrix_moment
#print axioms forward_cubic_eval_at_first_clock

end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic
