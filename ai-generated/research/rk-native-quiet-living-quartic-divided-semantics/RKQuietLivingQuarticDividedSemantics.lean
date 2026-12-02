module

public import RKQuietLivingQuarticTapeData
public import RKWeightXJacobiSixPlane

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The genuine polynomial divided differences behind the quiet-living quartic tape -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open Polynomial RKResearch.Certified.Arithmetic

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem eval_integer_tape_polynomial (z : K) (p : IntegerTape.Tape) :
    (IntegerTape.evaluate (X:K[X]) p).eval z=IntegerTape.evaluate z p := by
  induction p with
  | nil=>simp only [IntegerTape.evaluate_nil,eval_zero]
  | cons a p ih=>
    simp only [IntegerTape.evaluate_cons,eval_add,eval_mul,eval_X,eval_intCast,ih]

private theorem eval_bivariate_tape_polynomial (z y : K) (p : IntegerBivariateTape.Tape) :
    (IntegerBivariateTape.evaluate (X:K[X]) (C y) p).eval z=IntegerBivariateTape.evaluate z y p := by
  induction p with
  | nil=>simp only [IntegerBivariateTape.evaluate_nil,eval_zero]
  | cons a p ih=>
    simp only [IntegerBivariateTape.evaluate_cons,eval_add,eval_mul,eval_C,
      eval_integer_tape_polynomial,ih]

def firstDivided (y : K) : K[X] :=
  C (13:K)*IntegerBivariateTape.evaluate (X:K[X]) (C y) gateF

theorem firstDivided_eval (z y : K) :
    (firstDivided y).eval z=(13:K)*IntegerBivariateTape.evaluate z y gateF := by
  rw [firstDivided,eval_mul,eval_C,eval_bivariate_tape_polynomial]

def secondDividedCoeffTape : Fin 5→IntegerBivariateTape.Tape :=
  ![[[-3640,16380,-32760,30030,-10296],[54600,-262080,546000,-514800,180180],[-262080,1310400,-2808000,2702700,-960960],[546000,-2808000,6142500,-6006000,2162160],[-514800,2702700,-6006000,5945940,-2162160],[180180,-960960,2162160,-2162160,792792]],[[16380,-32760,30030,-10296],[-262080,546000,-514800,180180],[1310400,-2808000,2702700,-960960],[-2808000,6142500,-6006000,2162160],[2702700,-6006000,5945940,-2162160],[-960960,2162160,-2162160,792792]],[[-32760,30030,-10296],[546000,-514800,180180],[-2808000,2702700,-960960],[6142500,-6006000,2162160],[-6006000,5945940,-2162160],[2162160,-2162160,792792]],[[30030,-10296],[-514800,180180],[2702700,-960960],[-6006000,2162160],[5945940,-2162160],[-2162160,792792]],[[-10296],[180180],[-960960],[2162160],[-2162160],[792792]]]

def secondDivided (x y : K) : K[X] := by
  classical
  exact ofFn 5 (fun j=>IntegerBivariateTape.evaluate x y (secondDividedCoeffTape j))

theorem secondDivided_eval (z x y : K) :
    (secondDivided x y).eval z=
      ∑ j : Fin 5,IntegerBivariateTape.evaluate x y (secondDividedCoeffTape j)*z^j.val := by
  classical
  rw [secondDivided,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial]

/-- The displayed coefficient tape is the first actual polynomial
divided difference, including the exact content 13. -/
theorem firstDivided_identity (y : K) :
    (X-C y)*firstDivided y=
      C ((weightXJacobiFive K).eval y)*weightXJacobiSix K-
        C ((weightXJacobiSix K).eval y)*weightXJacobiFive K := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply Polynomial.funext
  intro z
  simp only [eval_mul,eval_sub,eval_X,eval_C,firstDivided_eval,
    weight_x_jacobi_five_eval,weight_x_jacobi_six_eval]
  norm_num [gateF,IntegerBivariateTape.evaluate,IntegerTape.evaluate] <;> ring

/-- The second numerator division is again a polynomial identity,
so no separate singular specialization is assumed. -/
theorem secondDivided_identity (x y : K) :
    (X-C x)*secondDivided x y=firstDivided y-C ((firstDivided y).eval x) := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply Polynomial.funext
  intro z
  simp only [eval_mul,eval_sub,eval_X,eval_C,firstDivided_eval,secondDivided_eval,
    Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [gateF,secondDividedCoeffTape,IntegerBivariateTape.evaluate,IntegerTape.evaluate] <;> ring

#print axioms firstDivided_eval
#print axioms secondDivided_eval
#print axioms firstDivided_identity
#print axioms secondDivided_identity

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
