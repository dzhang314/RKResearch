module
public import ERKNativeFinitePolynomialMultiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

theorem anchored_free_shift_pole_read (x a γ L L2 : K)
    (x0 : x ≠ 0) (x1 : 1-x ≠ 0) (xg : x-γ ≠ 0) (g0 : γ ≠ 0)
    (J : x*(1-x)*(2*L+(x-γ)*L2)+(2-4*x)*(x-γ)*L=0) :
    x^2*L+(x-a)*(4*x*L+x^2*L2)-(2*a/γ)*x*(x-γ)*L=
      (3-2*a/γ+(x-a)*(2/(1-x)-2/(x-γ)))*(x^2*L) := by
  have ss : L2=-(2*x*(1-x)+(2-4*x)*(x-γ))*L/(x*(1-x)*(x-γ)) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero x0 x1) xg)).mpr (by linear_combination J)
  rw [ss]
  field_simp [x0,x1,xg,g0]
  <;> ring

variable [CharZero K]

private def twoFixedPoleCross (a γ k : K) : K[X] :=
  (X-C a)*(C 2*(X-C γ)-C 2*(1-X))-C k*((1-X)*(X-C γ))

/-- If the two poles are at distinct genuinely fixed nodes,
no numerical shift can make their difference constant on four
other numerical nodes. The shift itself may be either pole or
the true origin. -/
theorem anchored_free_two_poles_not_constant (S : Finset K) (many : 4 ≤ S.card)
    {a γ k : K} (g1 : γ ≠ 1) (good : ∀ x ∈ S,x ≠ 1 ∧ x ≠ γ)
    (constant : ∀ x ∈ S,(x-a)*(2/(1-x)-2/(x-γ))=k) : False := by
  let F := twoFixedPoleCross a γ k
  have d1 : (1-X:K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have c1 : (C 2*(X-C γ)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have c2 : (C (2:K)*(1-X)).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans d1
  have left : ((X-C a)*(C 2*(X-C γ)-C 2*(1-X))).natDegree ≤ 2 := by
    have cap := natDegree_mul_le (p:=X-C a) (q:=C 2*(X-C γ)-C 2*(1-X))
    have inner := (natDegree_sub_le _ _).trans (max_le c1 c2)
    rw [natDegree_X_sub_C] at cap
    omega
  have right : (C k*((1-X)*(X-C γ))).natDegree ≤ 2 := by
    apply (natDegree_C_mul_le _ _).trans
    have cap := natDegree_mul_le (p:=(1-X:K[X])) (q:=X-C γ)
    rw [natDegree_X_sub_C] at cap
    omega
  have deg : F.natDegree ≤ 2 := (natDegree_sub_le _ _).trans (max_le left right)
  have evalF (x : K) : F.eval x=(x-a)*(2*(x-γ)-2*(1-x))-k*((1-x)*(x-γ)) := by
    simp only [F,twoFixedPoleCross,eval_sub,eval_mul,eval_X,eval_C,eval_one]
  have f0 : F=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid S (by omega)
      (by rw [natDegree_zero]; omega)
    intro x hx
    have x1 := sub_ne_zero.mpr (good x hx).1.symm
    have xg := sub_ne_zero.mpr (good x hx).2
    have e : k*((1-x)*(x-γ))=(x-a)*(2*(x-γ)-2*(1-x)) := by
      calc
        _ = ((x-a)*(2/(1-x)-2/(x-γ)))*((1-x)*(x-γ)) := by rw [constant x hx]
        _ = _ := by field_simp [x1,xg] <;> ring
    rw [evalF,eval_zero,e,sub_self]
  have at1 := evalF (1:K)
  have atγ := evalF γ
  rw [f0,eval_zero] at at1 atγ
  have n : (2:K)*(1-γ) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr g1.symm)
  have a1 : a=1 := by
    have h : (1-a)*(2*(1-γ))=0 := by linear_combination -at1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right n)).symm
  have bad : (γ-1)*(-(2*(1-γ)))=0 := by
    rw [a1] at atγ
    linear_combination -atγ
  exact (mul_ne_zero (sub_ne_zero.mpr g1) (neg_ne_zero.mpr n)) bad

#print axioms anchored_free_shift_pole_read
#print axioms anchored_free_two_poles_not_constant
end
end RKResearch.Certified.Graded.ERK12
end
