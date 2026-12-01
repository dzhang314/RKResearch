module
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The initial genuine grade-three vector's scalar polynomial
has zero at physical origin. -/
def rawPrefixCubic (a d e : K) : K[X] :=
  monomial 1 a+monomial 2 d+monomial 3 e

theorem raw_prefix_cubic_degree (a d e : K) : (rawPrefixCubic a d e).natDegree≤3 := by
  unfold rawPrefixCubic
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_monomial_le a (m:=1)).trans (by decide))
      ((natDegree_monomial_le d (m:=2)).trans (by decide))) (natDegree_monomial_le e)

theorem raw_prefix_cubic_primitive (a d e x : K) (k : ℕ) :
    (primitive ((X:K[X])^k*rawPrefixCubic a d e)).eval x =
      a*x^(k+2)/((k+2:ℕ):K)+d*x^(k+3)/((k+3:ℕ):K)+e*x^(k+4)/((k+4:ℕ):K) := by
  simp only [rawPrefixCubic,mul_add,X_pow_mul_monomial,map_add,primitive_monomial,
    eval_add,eval_monomial]
  ring

/-- If the first actual living receiver is at x and a genuine
cubic is seen there only through a predecessor at the same x,
its first three moments determine the normalized Jacobi shape. -/
theorem raw_prefix_cubic_first_three_moments_shape (a d e x h : K)
    (nx : x≠0) (nh : h≠0)
    (pay : ∀ k≤2,(primitive ((X:K[X])^k*rawPrefixCubic a d e)).eval x=x^k*h) :
    a=e*x^2/5 ∧ d= -(e*x) ∧ e≠0 := by
  have h0 := pay 0 (by decide)
  have h1 := pay 1 (by decide)
  have h2 := pay 2 (by decide)
  rw [raw_prefix_cubic_primitive] at h0 h1 h2
  norm_num at h0 h1 h2
  have all0 : x^3*(10*a+5*d*x+3*e*x^2)=0 := by
    linear_combination (60*x)*h0 - 60*h1
  have all1 : x^4*(5*a+3*d*x+2*e*x^2)=0 := by
    linear_combination (60*x)*h1 - 60*h2
  have z0 := (mul_eq_zero.mp all0).resolve_left (pow_ne_zero _ nx)
  have z1 := (mul_eq_zero.mp all1).resolve_left (pow_ne_zero _ nx)
  have bc : x*(d+e*x)=0 := by linear_combination 2*z1-z0
  have db : d= -(e*x) := (eq_neg_iff_add_eq_zero).mpr ((mul_eq_zero.mp bc).resolve_left nx)
  have ac : a=e*x^2/5 := by linear_combination (3/5)*z0-z1
  refine ⟨ac,db,?_⟩
  intro z
  rw [ac,db,z] at h0
  apply nh
  simpa using h0.symm

theorem raw_prefix_cubic_delta_primitive_zero (e x y : K) :
    (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval y =
      e*(y^2*(y-x)^2*(2*y-x)/10) := by
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  have expr : (X-C x)*P=X^1*P-x • (X^0*P) := by
    rw [pow_one,pow_zero,one_mul,smul_eq_C_mul,sub_mul]
  rw [show rawPrefixCubic (e*x^2/5) (-(e*x)) e=P from rfl,expr,map_sub,map_smul,eval_sub,eval_smul]
  unfold P
  rw [raw_prefix_cubic_primitive,raw_prefix_cubic_primitive]
  norm_num [smul_eq_mul]
  ring

theorem raw_prefix_cubic_delta_primitive_one (e x y : K) :
    (primitive ((X:K[X])*(((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e))).eval y =
      e*(y^3*(y-x)^2*(5*y-2*x)/30) := by
  let P := rawPrefixCubic (e*x^2/5) (-(e*x)) e
  have expr : X*((X-C x)*P)=X^2*P-x • (X^1*P) := by
    rw [smul_eq_C_mul,pow_one,pow_two]
    ring
  rw [show rawPrefixCubic (e*x^2/5) (-(e*x)) e=P from rfl,expr,map_sub,map_smul,eval_sub,eval_smul]
  unfold P
  rw [raw_prefix_cubic_primitive,raw_prefix_cubic_primitive]
  norm_num [smul_eq_mul]
  ring

/-- The two paid real primitives cannot both vanish at a different
nonzero second numerical clock. No numerical chronology or order
on the coefficient field is assumed here. -/
theorem raw_prefix_cubic_two_distinct_live_moments_ne_zero (e x y : K)
    (eN : e≠0) (yN : y≠0) (xy : y≠x)
    (z0 : (primitive (((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e)).eval y=0)
    (z1 : (primitive ((X:K[X])*(((X:K[X])-C x)*rawPrefixCubic (e*x^2/5) (-(e*x)) e))).eval y=0) :
    False := by
  rw [raw_prefix_cubic_delta_primitive_zero] at z0
  rw [raw_prefix_cubic_delta_primitive_one] at z1
  have k0 := (div_eq_iff (by norm_num : (10:K)≠0)).mp ((mul_eq_zero.mp z0).resolve_left eN)
  have k1 := (div_eq_iff (by norm_num : (30:K)≠0)).mp ((mul_eq_zero.mp z1).resolve_left eN)
  rw [zero_mul] at k0 k1
  have two := (mul_eq_zero.mp k0).resolve_left
    (mul_ne_zero (pow_ne_zero _ yN) (pow_ne_zero _ (sub_ne_zero.mpr xy)))
  have five := (mul_eq_zero.mp k1).resolve_left
    (mul_ne_zero (pow_ne_zero _ yN) (pow_ne_zero _ (sub_ne_zero.mpr xy)))
  apply yN
  linear_combination five - 2*two

#print axioms raw_prefix_cubic_first_three_moments_shape
#print axioms raw_prefix_cubic_two_distinct_live_moments_ne_zero

end
end RKResearch.Certified.Graded
end
