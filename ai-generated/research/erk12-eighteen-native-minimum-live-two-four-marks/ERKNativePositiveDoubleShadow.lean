module
public import ERKNativePositiveSingleShadow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Exact square decomposition of the weight-X order-three
Gram at the true stage clock. No restriction on the signs or
relative magnitudes of a, b, and x. -/
theorem primitive_X_two_squared_factors_value (a b x : K) :
    (primitive (X*(X-C a)^2*(X-C b)^2)).eval x =
      x^2*((1/2:K)*(a*b-(2/3:K)*(a+b)*x+x^2/2)^2+
        (1/36:K)*(-(a+b)*x+(6/5:K)*x^2)^2+(1/600:K)*(x^2)^2) := by
  have expand : X*(X-C a)^2*(X-C b)^2 =
      monomial 5 (1:K)+monomial 4 (-(2:K)*(a+b))+
      monomial 3 ((a+b)^2+2*a*b)+monomial 2 (-(2:K)*a*b*(a+b))+
      monomial 1 ((a*b)^2) := by
    simp only [←C_mul_X_pow_eq_monomial,map_one,map_mul,map_neg,map_add,map_pow,
      map_ofNat,pow_one,one_mul]
    ring
  rw [expand,map_add,map_add,map_add,map_add,eval_add,eval_add,eval_add,eval_add]
  simp only [primitive_monomial,eval_monomial,Nat.reduceAdd,Nat.cast_ofNat]
  ring

theorem primitive_X_two_squared_factors_positive [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) {x : K} (nz : x≠0) :
    0< (primitive (X*(X-C a)^2*(X-C b)^2)).eval x := by
  rw [primitive_X_two_squared_factors_value]
  have x2 : 0< x^2 := sq_pos_of_ne_zero nz
  have last : 0< (1/600:K)*(x^2)^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero x2.ne')
  have f : 0≤ (1/2:K)*(a*b-(2/3:K)*(a+b)*x+x^2/2)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have g : 0≤ (1/36:K)*(-(a+b)*x+(6/5:K)*x^2)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  exact mul_pos x2 (add_pos_of_nonneg_of_pos (add_nonneg f g) last)

#print axioms primitive_X_two_squared_factors_value
#print axioms primitive_X_two_squared_factors_positive

end
end RKResearch.Certified.Graded
end
