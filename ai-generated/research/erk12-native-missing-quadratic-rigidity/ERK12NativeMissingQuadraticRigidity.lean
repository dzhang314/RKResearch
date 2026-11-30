module
public import ERK12NativeMissingModelCanonical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

private theorem literal_double_model_derivative (x γ κ : K) (P : K[X]) :
    (((X:K[X])^2*((X-C γ)^2*(C κ*P))).derivative).eval x =
      κ*(2*x*(x-γ)^2*P.eval x+2*x^2*(x-γ)*P.eval x+x^2*(x-γ)^2*P.derivative.eval x) := by
  simp only [derivative_mul,derivative_C,derivative_X_pow,derivative_X_sub_C_sq,
    eval_add,eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_zero,zero_mul,zero_add]
  norm_num
  <;> ring

private noncomputable def missingMultiplierCross (a γ k : K) : K[X] :=
  monomial 2 (4-k)+monomial 1 (-4*a-2*γ+k*γ)+C (2*a*γ)

private theorem missing_multiplier_cross_eval (a γ k x : K) :
    (missingMultiplierCross a γ k).eval x=(x-a)*(2*(x-γ)+2*x)-k*x*(x-γ) := by
  simp only [missingMultiplierCross,eval_add,eval_monomial,eval_C,pow_one]
  ring

private theorem missing_multiplier_cross_degree (a γ k : K) :
    (missingMultiplierCross a γ k).natDegree≤2 := by
  unfold missingMultiplierCross
  repeat' apply natDegree_add_le_of_degree_le
  all_goals first
    | (apply (natDegree_monomial_le _).trans; decide)
    | simp

/-- Grid-independent missing-one-model quadratic rigidity. A
double-origin-anchored, degree-six lifted family cannot vanish
with its derivative at a nonzero missing clock while its
active derivative reads preserve the same weighted P₂ family.
The four active clocks need not be roots of any given model. -/
theorem missing_model_quadratic_derivative_family_false
    (S : Finset K) (many : 4≤S.card) {γ a : K} (γ0 : γ≠0)
    (z : K→K) (support : ∀ x∈S,x≠0 ∧ x≠γ ∧ z x≠0)
    (U : K[X]→K[X])
    (degree : ∀ P : K[X],P.natDegree≤2 → (U P).natDegree≤4)
    (atγ : ∀ P : K[X],P.natDegree≤2 → ((X:K[X])^2*U P).eval γ=0)
    (derγ : ∀ P : K[X],P.natDegree≤2 → (((X:K[X])^2*U P).derivative).eval γ=0)
    (value : ∀ P : K[X],P.natDegree≤2 → ∀ x∈S,
      ((X:K[X])^2*U P).eval x=(x-a)*z x*P.eval x)
    (preserve : ∀ P : K[X],P.natDegree≤2 → ∃ Q : K[X],Q.natDegree≤2 ∧
      ∀ x∈S,(((X:K[X])^2*U P).derivative).eval x=z x*Q.eval x) :
    False := by
  obtain ⟨κ,_,formula,canonical⟩ := missing_model_quadratic_lifts_canonical
    S many γ0 z support U degree atγ derγ value
  let G : K→K := fun x=>(x-a)*(2/x+2/(x-γ))
  have diagonal (P : K[X]) (pd : P.natDegree≤2) :
      ∃ Q : K[X],Q.natDegree≤2 ∧ ∀ x∈S,Q.eval x=G x*P.eval x := by
    obtain ⟨Q,qd,reads⟩ := preserve P pd
    let V := Q-(X-C a)*P.derivative
    have Vd : V.natDegree≤2 := by
      apply (natDegree_sub_le _ _).trans
      have v := natDegree_mul_le (p:=X-C a) (q:=P.derivative)
      rw [natDegree_X_sub_C] at v
      have d := natDegree_derivative_le P
      exact max_le qd (by omega)
    refine ⟨V,Vd,fun x hx=>?_⟩
    obtain ⟨x0,xd,xz⟩ := support x hx
    have d0 : x-γ≠0 := sub_ne_zero.mpr xd
    have eq := reads x hx
    rw [canonical P pd,literal_double_model_derivative] at eq
    have den : x^2*(x-γ)^2*(2/x+2/(x-γ))=2*x*(x-γ)^2+2*x^2*(x-γ) := by
      field_simp [x0,d0]
      <;> ring
    have shape : Q.eval x = (x-a)*P.derivative.eval x+G x*P.eval x := by
      apply mul_left_cancel₀ xz
      calc
        _ = κ*(2*x*(x-γ)^2*P.eval x+2*x^2*(x-γ)*P.eval x+x^2*(x-γ)^2*P.derivative.eval x) := eq.symm
        _ = (κ*x^2*(x-γ)^2)*(P.derivative.eval x+(2/x+2/(x-γ))*P.eval x) := by
          linear_combination -(κ*P.eval x)*den
        _ = z x*((x-a)*P.derivative.eval x+G x*P.eval x) := by
          rw [←formula x hx]
          dsimp only [G]
          ring
    simp only [V,eval_sub,eval_mul,eval_X,eval_C,shape]
    ring
  obtain ⟨F,Fd,Fread⟩ := diagonal 1 (by simp)
  have base (x : K) (hx : x∈S) : F.eval x=G x := by simpa using Fread x hx
  obtain ⟨k,eq⟩ := finite_bounded_polynomial_multiplier_constant S 2 (by omega) F Fd
    (fun P pd=>by
      obtain ⟨Q,qd,qeval⟩ := diagonal P pd
      exact ⟨Q,qd,fun x hx=>by rw [base x hx]; exact qeval x hx⟩)
  have van : missingMultiplierCross a γ k=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid S
    · have b := missing_multiplier_cross_degree a γ k
      omega
    · rw [natDegree_zero]; omega
    · intro x hx
      obtain ⟨x0,xd,_⟩ := support x hx
      have e := base x hx
      rw [eq,eval_C] at e
      change k=(x-a)*(2/x+2/(x-γ)) at e
      have h : k*x*(x-γ)=(x-a)*(2*(x-γ)+2*x) := by
        calc
          _ = ((x-a)*(2/x+2/(x-γ)))*x*(x-γ) := by rw [←e]
          _ = _ := by field_simp [x0,sub_ne_zero.mpr xd] <;> ring
      rw [missing_multiplier_cross_eval,eval_zero,h,sub_self]
  have at0 := missing_multiplier_cross_eval a γ k 0
  have atM := missing_multiplier_cross_eval a γ k γ
  rw [van,eval_zero] at at0 atM
  have a0 : a=0 := by
    have e : (2:K)*a*γ=0 := by linear_combination -at0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right γ0)).resolve_left (by norm_num)
  have bad : (2:K)*γ*γ=0 := by
    rw [a0] at atM
    linear_combination -atM
  exact (mul_ne_zero (mul_ne_zero (by norm_num) γ0) γ0) bad

#print axioms missing_model_quadratic_derivative_family_false

end RKResearch.Certified.Graded.ERK12
end
