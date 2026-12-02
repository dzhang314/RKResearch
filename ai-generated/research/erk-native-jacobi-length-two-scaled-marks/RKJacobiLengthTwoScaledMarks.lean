module

public import RKJacobiLengthTwoPrimitive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fraction-free second-mark witnesses for three Jacobi profiles -/
namespace RKCert.Forward.LiteralLengthTwo

open Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- The profile-zero primitive scaled by 2*n*(n+1). -/
noncomputable def markZero (n : R) (D : R[X]) : R[X] :=
  C (2*n*(n+1))*(X^2*(X-1)*D)-C (2*(n+1))*anchorTwo D+C (n+2)*anchorOne D

/-- The profile-one primitive scaled by n+1. -/
noncomputable def markOne (n : R) (D : R[X]) : R[X] :=
  C (n+1)*(X^2*D)-anchorOne D

/-- The profile-two primitive scaled by 2. -/
noncomputable def markTwo (D : R[X]) : R[X] := -(X^2*D.derivative)

theorem markZero_derivative (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (markZero n D).derivative =
      C (2*n*(n+1))*(X-1)*X^2*D.derivative-C (n^2*(n+1))*(2*X-1)*X*D := by
  rw [markZero,derivative_add,derivative_sub,derivative_C_mul,derivative_C_mul,
    derivative_C_mul,anchorOne_derivative n D h,anchorTwo_derivative n D h]
  simp only [derivative_mul,derivative_X_pow,derivative_X,derivative_sub,derivative_one,
    sub_zero,Nat.reduceSub,Nat.cast_ofNat,pow_one,map_add,map_mul,map_pow,map_ofNat,map_one]
  ring

theorem markOne_derivative (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (markOne n D).derivative=C (n+1)*(X^2*D.derivative-C n*X*D) := by
  rw [markOne,derivative_sub,derivative_C_mul,anchorOne_derivative n D h]
  simp only [derivative_mul,derivative_X_pow,Nat.reduceSub,Nat.cast_ofNat,pow_one,
    map_add,map_mul,map_ofNat,map_one]
  ring

theorem markTwo_derivative (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (X-1)*(markTwo D).derivative=2*X^2*D.derivative-C (n*(n+3))*X*D := by
  rw [markTwo,derivative_neg,mul_neg,weighted_derivative_jacobi_u n D h]
  ring

theorem mark_witnesses_anchored (n : R) (D : R[X]) :
    (markZero n D).eval 0=0 ∧ (markOne n D).eval 0=0 ∧ (markTwo D).eval 0=0 := by
  simp [markZero,markOne,markTwo,anchorOne,anchorTwo]

/-- The three marked primitive values without division at any root. -/
theorem mark_witnesses_at_root (n x : R) (D : R[X]) (h : D.eval x=0) :
    (markZero n D).eval x=(n+2-2*(n+1)*x)*(x-1)*x^2*D.derivative.eval x ∧
    (markOne n D).eval x=(1-x)*x^2*D.derivative.eval x ∧
    (markTwo D).eval x= -(x^2*D.derivative.eval x) := by
  constructor
  · simp only [markZero,anchorOne,anchorTwo,eval_add,eval_sub,eval_mul,eval_pow,
      eval_X,eval_C,eval_one,h,mul_zero,zero_add,zero_sub]
    ring
  constructor
  · simp only [markOne,anchorOne,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,
      eval_add,h,mul_zero,zero_add,zero_sub]
    ring
  · simp [markTwo]

#print axioms markZero_derivative
#print axioms markOne_derivative
#print axioms markTwo_derivative
#print axioms mark_witnesses_anchored
#print axioms mark_witnesses_at_root

end RKCert.Forward.LiteralLengthTwo
end
