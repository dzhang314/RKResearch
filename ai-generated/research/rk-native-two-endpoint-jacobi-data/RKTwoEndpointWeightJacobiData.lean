module

public import RKFormalPrimitiveMarkKernel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Low-degree Jacobi coefficients and exact unit moments with weight X(1-X) -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial NativeMoments
open scoped Classical Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def twoEndpointJacobiFour (K : Type*) [Field K] : K[X] := ofFn 5 (![(1:K),-14,56,-84,42])
def twoEndpointJacobiFive (K : Type*) [Field K] : K[X] := ofFn 6 (![(-1:K),20,-120,300,-330,132])

theorem two_endpoint_jacobi_four_natDegree_le : (twoEndpointJacobiFour K).natDegree≤4 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤5) _)

theorem two_endpoint_jacobi_five_natDegree_le : (twoEndpointJacobiFive K).natDegree≤5 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤6) _)

theorem two_endpoint_jacobi_four_top_coeff : (twoEndpointJacobiFour K).coeff 4=42 := by
  rw [twoEndpointJacobiFour,ofFn_coeff_eq_val_of_lt _ (by decide : 4<5)]
  norm_num

theorem two_endpoint_jacobi_five_top_coeff : (twoEndpointJacobiFive K).coeff 5=132 := by
  rw [twoEndpointJacobiFive,ofFn_coeff_eq_val_of_lt _ (by decide : 5<6)]
  norm_num

theorem two_endpoint_jacobi_four_eval (x : K) :
    (twoEndpointJacobiFour K).eval x=42*x^4-84*x^3+56*x^2-14*x+1 := by
  rw [twoEndpointJacobiFour,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num <;> ring

theorem two_endpoint_jacobi_five_eval (x : K) :
    (twoEndpointJacobiFive K).eval x=132*x^5-330*x^4+300*x^3-120*x^2+20*x-1 := by
  rw [twoEndpointJacobiFive,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num <;> ring

theorem unit_primitive_ofFn {n : ℕ} (a : Fin n→K) (k : ℕ) :
    (primitive (X^k*ofFn n a)).eval 1=∑ j : Fin n,a j/((k+j.val+1:ℕ):K) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
  congr 2
  omega

def twoEndpointMoment (k : ℕ) : (K[X]) →ₗ[K] K :=
  (leval 1).comp (primitive.comp (LinearMap.mulLeft K (X^(k+1)*(1-X))))

theorem two_endpoint_moment_apply (k : ℕ) (P : K[X]) :
    twoEndpointMoment k P=(primitive (X^(k+1)*((1-X)*P))).eval 1 := by
  change (primitive ((X^(k+1)*(1-X))*P)).eval 1=_
  rw [mul_assoc]

theorem two_endpoint_moment_mul_X (k : ℕ) (P : K[X]) :
    twoEndpointMoment k (X*P)=twoEndpointMoment (k+1) P := by
  rw [two_endpoint_moment_apply,two_endpoint_moment_apply]
  have eq : X^(k+1)*((1-X)*(X*P))=X^(k+1+1)*((1-X)*P) := by
    rw [pow_succ (X:K[X]) (k+1)]
    ring
  rw [eq]

private theorem endpoint_moments_formula {n : ℕ} (a : Fin n→K) (k : ℕ) :
    twoEndpointMoment k (ofFn n a)=
      (∑ j : Fin n,a j/((k+1+j.val+1:ℕ):K))-
      (∑ j : Fin n,a j/((k+2+j.val+1:ℕ):K)) := by
  rw [two_endpoint_moment_apply,sub_mul,one_mul,mul_sub,←mul_assoc,←pow_succ,
    map_sub,eval_sub,unit_primitive_ofFn,unit_primitive_ofFn]

theorem two_endpoint_jacobi_four_moments (k : Fin 4) :
    twoEndpointMoment k.val (twoEndpointJacobiFour K)=0 := by
  rw [twoEndpointJacobiFour,endpoint_moments_formula]
  fin_cases k <;> norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

theorem two_endpoint_jacobi_five_moments (k : Fin 5) :
    twoEndpointMoment k.val (twoEndpointJacobiFive K)=0 := by
  rw [twoEndpointJacobiFive,endpoint_moments_formula]
  fin_cases k <;> norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

#print axioms two_endpoint_jacobi_four_moments
#print axioms two_endpoint_jacobi_five_moments

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
