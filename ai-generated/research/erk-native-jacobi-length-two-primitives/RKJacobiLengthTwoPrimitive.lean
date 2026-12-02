module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform anchored Jacobi primitives without division -/
namespace RKCert.Forward.LiteralLengthTwo

open Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- The ODE for a shifted Legendre derivative. The identities
only need this equation, not a specific representative. -/
def JacobiEquation (n : R) (D : R[X]) : Prop :=
  X*(1-X)*D.derivative.derivative+(2-4*X)*D.derivative+C (n*(n+3))*D=0

noncomputable def anchorOne (D : R[X]) : R[X] :=
  X^2*D+X^2*(X-1)*D.derivative

noncomputable def anchorTwo (D : R[X]) : R[X] :=
  X^2*D+X^3*(X-1)*D.derivative

theorem anchorOne_derivative (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (anchorOne D).derivative=C ((n+1)*(n+2))*X*D := by
  simp only [JacobiEquation,map_mul,map_add,map_ofNat] at h
  simp only [anchorOne,derivative_mul,derivative_X_pow,derivative_X,
    derivative_sub,derivative_one,sub_zero,Nat.reduceSub,Nat.cast_ofNat,pow_one,
    map_mul,map_add,map_one,map_ofNat]
  linear_combination (-(X : R[X]))*h

theorem anchorTwo_derivative (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (anchorTwo D).derivative=C (n*(n+3))*X^2*D+2*X*D := by
  simp only [JacobiEquation,map_mul,map_add,map_ofNat] at h
  simp only [anchorTwo,derivative_mul,derivative_X_pow,derivative_X,
    derivative_sub,derivative_one,sub_zero,Nat.reduceSub,Nat.cast_ofNat,pow_one,
    map_mul,map_add,map_ofNat]
  linear_combination (-(X : R[X])^2)*h

theorem weighted_derivative_jacobi_u (n : R) (D : R[X]) (h : JacobiEquation n D) :
    (X-1)*(X^2*D.derivative).derivative=C (n*(n+3))*X*D-2*X^2*D.derivative := by
  simp only [JacobiEquation,map_mul,map_add,map_ofNat] at h
  simp only [derivative_mul,derivative_X_pow,Nat.reduceSub,Nat.cast_ofNat,
    pow_one,map_mul,map_add,map_ofNat]
  linear_combination (-(X : R[X]))*h

#print axioms anchorOne_derivative
#print axioms anchorTwo_derivative
#print axioms weighted_derivative_jacobi_u

end RKCert.Forward.LiteralLengthTwo
end
