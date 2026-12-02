module

public import RKQuietLivingQuarticDividedSemantics
public import RKPaidBackwardModelPairing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact forward and backward normalizations for the quiet-living quartic tape -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open Polynomial RKResearch.Certified.Arithmetic

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem primitive_secondDivided_eval (z x y : K) :
    (primitive (secondDivided x y)).eval z=∑ j : Fin 5,
      IntegerBivariateTape.evaluate x y (secondDividedCoeffTape j)/((j.val+1:ℕ):K)*z^(j.val+1) := by
  classical
  rw [secondDivided,ofFn_eq_sum_monomial,map_sum,eval_finsetSum]
  simp only [primitive_monomial,eval_monomial]

private theorem marked_primitive_secondDivided_eval (z x y : K) :
    (primitive (X*secondDivided x y)).eval z=∑ j : Fin 5,
      IntegerBivariateTape.evaluate x y (secondDividedCoeffTape j)/((j.val+2:ℕ):K)*z^(j.val+2) := by
  classical
  rw [secondDivided,ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (X:K[X])=X^1 by simp,X_pow_mul_monomial,primitive_monomial,eval_monomial]

/-- The normalized forward equation uses only the usual nonzero
clock factor x squared. The exact rational content is 13/10. -/
theorem normalized_forward_primitive (x y : K) :
    (10:K)*(primitive (X*secondDivided x y)).eval x=
      (13:K)*x^2*IntegerBivariateTape.evaluate x y gateP := by
  rw [marked_primitive_secondDivided_eval]
  simp only [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [gateP,secondDividedCoeffTape,IntegerBivariateTape.evaluate,IntegerTape.evaluate] <;> ring

/-- The normalized backward equation includes the exact factor
one minus y; the unit-clock branch does not divide by it. -/
theorem normalized_backward_primitive (x y : K) :
    (10:K)*(paidBackwardPolynomial (secondDivided x y)).eval y=
      (13:K)*(1-y)*IntegerBivariateTape.evaluate x y gateQ := by
  simp only [paidBackwardPolynomial,formalUnitMoment,eval_sub,eval_C,
    primitive_secondDivided_eval,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,one_pow,mul_one]
  norm_num [gateQ,secondDividedCoeffTape,IntegerBivariateTape.evaluate,IntegerTape.evaluate] <;> ring

#print axioms normalized_forward_primitive
#print axioms normalized_backward_primitive

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
