module
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The exact single-shadow primitive, in a form whose strict
sign is manifest for nonzero x even outside [0,1]. -/
theorem primitive_X_one_squared_factor_value (a x : K) :
    (primitive (X*(X-C a)^2)).eval x =
      x^2*((1/2:K)*(a-(2/3:K)*x)^2+(1/36:K)*x^2) := by
  have expand : X*(X-C a)^2 =
      monomial 3 (1:K)+monomial 2 (-(2:K)*a)+monomial 1 (a^2) := by
    rw [←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
    simp only [map_one,map_mul,map_neg,map_pow,map_ofNat,pow_one,one_mul]
    ring
  rw [expand,map_add,map_add,eval_add,eval_add]
  simp only [primitive_monomial,eval_monomial,Nat.reduceAdd,Nat.cast_ofNat]
  ring

theorem primitive_X_one_squared_factor_positive [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) {x : K} (nz : x≠0) :
    0<(primitive (X*(X-C a)^2)).eval x := by
  rw [primitive_X_one_squared_factor_value]
  have x2 : 0<x^2 := sq_pos_of_ne_zero nz
  have good : 0<(1/36:K)*x^2 := mul_pos (by norm_num) x2
  have other : 0≤(1/2:K)*(a-(2/3:K)*x)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  exact mul_pos x2 (add_pos_of_nonneg_of_pos other good)

#print axioms primitive_X_one_squared_factor_value
#print axioms primitive_X_one_squared_factor_positive

end
end RKResearch.Certified.Graded
end
