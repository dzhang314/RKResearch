module

public import RKQuietLivingQuarticArithmeticExit
public import RKQuietLivingQuarticPrimitiveSemantics

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fraction-free closure of the ordinary quartic dormant primitive system -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open Polynomial RKResearch.Certified.Arithmetic

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem scale_backward_eval (a y : K) (P : K[X]) :
    (paidBackwardPolynomial (C a*P)).eval y=a*(paidBackwardPolynomial P).eval y := by
  simp only [paidBackwardPolynomial,formalUnitMoment,eval_sub,eval_C]
  rw [←smul_eq_C_mul,map_smul,eval_smul,eval_smul]
  simp only [smul_eq_mul]
  ring

/-- The paid ordinary quartic system is impossible in characteristic
zero. We cancel only the monic polynomial factors X-x and X-y,
rather than divide by x-y or by a Jacobi value. At y=1 the
backward equation is allowed to be tautological. -/
theorem quiet_living_quartic_scalar_false (x y : K) (nx : x≠0) {R : K[X]}
    (rd : R.natDegree=4)
    (moments : ∀ k : Fin 5,
      (primitive (X^(1+k.val)*(R*(X-C x)*(X-C y)))).eval 1=0)
    (forward : (primitive (X*R)).eval x=0)
    (backward : (paidBackwardPolynomial R).eval y=0) : False := by
  let T := R*(X-C x)*(X-C y)
  have rn : R≠0 := by intro h; rw [h,natDegree_zero] at rd; omega
  have dT : T.natDegree=6 := by
    dsimp only [T]
    rw [natDegree_mul (mul_ne_zero rn (X_sub_C_ne_zero x)) (X_sub_C_ne_zero y),
      natDegree_mul rn (X_sub_C_ne_zero x)]
    simp only [rd,natDegree_X_sub_C]
  obtain ⟨a,b,plane⟩ := degree_six_weight_x_unit_moments_jacobi_plane dT.le moments
  have an : a≠0 := by
    intro zero
    rw [zero,map_zero,zero_mul,zero_add] at plane
    have small : T.natDegree≤5 := by
      rw [plane]
      exact (natDegree_C_mul_le b _).trans weight_x_jacobi_five_natDegree_le
    omega
  let j5 := (weightXJacobiFive K).eval y
  let j6 := (weightXJacobiSix K).eval y
  have tY : T.eval y=0 := by simp [T]
  have yEq : a*j6+b*j5=0 := by
    have eq := congrArg (fun P : K[X]=>P.eval y) plane
    simpa only [tY,eval_add,eval_mul,eval_C,j5,j6] using eq.symm
  have scaled : C j5*T=C a*((X-C y)*firstDivided y) := by
    rw [plane,firstDivided_identity]
    letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
    apply Polynomial.funext
    intro z
    simp only [eval_mul,eval_add,eval_sub,eval_C]
    have rel : a*(weightXJacobiSix K).eval y+b*(weightXJacobiFive K).eval y=0 := yEq
    dsimp only [j5]
    linear_combination ((weightXJacobiFive K).eval z)*rel
  have mFirst :
      (X-C y)*(C j5*((X-C x)*R))=(X-C y)*(C a*firstDivided y) := by
    calc
      _=C j5*T := by dsimp [T]; ring
      _=C a*((X-C y)*firstDivided y) := scaled
      _=_ := by ring
  have first := mul_left_cancel₀ (X_sub_C_ne_zero y) mFirst
  have fx : (firstDivided y).eval x=0 := by
    have e := congrArg (fun P : K[X]=>P.eval x) first
    simp only [eval_mul,eval_sub,eval_C,eval_X,sub_self,zero_mul,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left an
  have mSecond :
      (X-C x)*(C j5*R)=(X-C x)*(C a*secondDivided x y) := by
    calc
      _=C j5*((X-C x)*R) := by ring
      _=C a*firstDivided y := first
      _=C a*((X-C x)*secondDivided x y) := by
        rw [secondDivided_identity,fx,map_zero,sub_zero]
      _=_ := by ring
  have second := mul_left_cancel₀ (X_sub_C_ne_zero x) mSecond
  have marked : C j5*(X*R)=C a*(X*secondDivided x y) := by
    calc
      _=X*(C j5*R) := by ring
      _=X*(C a*secondDivided x y) := congrArg (fun P=>X*P) second
      _=_ := by ring
  have fp : (primitive (X*secondDivided x y)).eval x=0 := by
    have e := congrArg (fun P : K[X]=>(primitive P).eval x) marked
    simp only [←smul_eq_C_mul,map_smul,eval_smul,forward,smul_eq_mul,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left an
  have bp : (paidBackwardPolynomial (secondDivided x y)).eval y=0 := by
    have e := congrArg (fun P : K[X]=>(paidBackwardPolynomial P).eval y) second
    rw [scale_backward_eval,scale_backward_eval,backward,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left an
  have n13 : (13:K)≠0 := by norm_num
  have zeroF : IntegerBivariateTape.evaluate x y gateF=0 := by
    have e := firstDivided_eval x y
    rw [fx] at e
    exact (mul_eq_zero.mp e.symm).resolve_left n13
  have zeroP : IntegerBivariateTape.evaluate x y gateP=0 := by
    have e := normalized_forward_primitive x y
    rw [fp,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero n13 (pow_ne_zero 2 nx))
  by_cases y1 : y=1
  · rw [y1] at zeroF zeroP
    exact unit_clock_common_evaluation_false zeroF zeroP
  · have e := normalized_backward_primitive x y
    rw [bp,mul_zero] at e
    have zeroQ : IntegerBivariateTape.evaluate x y gateQ=0 :=
      (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero n13 (sub_ne_zero.mpr (Ne.symm y1)))
    exact nonunit_clock_common_evaluation_false zeroF zeroP zeroQ

#print axioms quiet_living_quartic_scalar_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
