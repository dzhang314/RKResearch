module
public import ERK12NativeMissingModelDoubleFactor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
open scoped Classical
variable {K : Type*} [Field K]

/-- A family whose value and derivative both vanish at the
missing model necessarily has a scalar multiple of its input
as the residual degree-two quotient at every true active node. -/
theorem missing_model_quadratic_lifts_canonical
    (S : Finset K) (many : 4≤S.card) {γ a : K} (γ0 : γ≠0)
    (z : K→K) (support : ∀ x∈S,x≠0 ∧ x≠γ ∧ z x≠0)
    (U : K[X]→K[X])
    (degree : ∀ P : K[X],P.natDegree≤2 → (U P).natDegree≤4)
    (atγ : ∀ P : K[X],P.natDegree≤2 → ((X:K[X])^2*U P).eval γ=0)
    (derγ : ∀ P : K[X],P.natDegree≤2 → (((X:K[X])^2*U P).derivative).eval γ=0)
    (value : ∀ P : K[X],P.natDegree≤2 → ∀ x∈S,
      ((X:K[X])^2*U P).eval x=(x-a)*z x*P.eval x) :
    ∃ κ : K,κ≠0 ∧ (∀ x∈S,(x-a)*z x=κ*x^2*(x-γ)^2) ∧
      ∀ P : K[X],P.natDegree≤2 → U P=(X-C γ)^2*(C κ*P) := by
  have obtainV (P : K[X]) (pd : P.natDegree≤2) :
      ∃ V : K[X],V.natDegree≤2 ∧ U P=(X-C γ)^2*V ∧
        ∀ x∈S,x^2*(x-γ)^2*V.eval x=(x-a)*z x*P.eval x := by
    obtain ⟨V,Vd,rep⟩ := double_anchor_missing_model_extract γ0 (U P) (degree P pd) (atγ P pd) (derγ P pd)
    refine ⟨V,Vd,rep,fun x hx=>?_⟩
    have e := value P pd x hx
    rw [rep,eval_mul,eval_pow,eval_X,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at e
    simpa only [mul_assoc] using e
  obtain ⟨H,Hd,_,hEval⟩ := obtainV 1 (by simp)
  have product (P : K[X]) (pd : P.natDegree≤2) (V : K[X])
      (ve : ∀ x∈S,x^2*(x-γ)^2*V.eval x=(x-a)*z x*P.eval x) :
      ∀ x∈S,V.eval x=H.eval x*P.eval x := by
    intro x hx
    have hv := hEval x hx
    rw [eval_one,mul_one] at hv
    have nz : x^2*(x-γ)^2≠0 := mul_ne_zero (pow_ne_zero _ (support x hx).1)
      (pow_ne_zero _ (sub_ne_zero.mpr (support x hx).2.1))
    apply mul_left_cancel₀ nz
    rw [←mul_assoc,hv]
    exact ve x hx
  obtain ⟨κ,HK⟩ := finite_bounded_polynomial_multiplier_constant S 2 (by omega) H Hd
    (fun P pD=>by
      obtain ⟨V,Vd,_,he⟩ := obtainV P pD
      exact ⟨V,Vd,product P pD V he⟩)
  have matchUp (x : K) (hx : x∈S) : (x-a)*z x=κ*x^2*(x-γ)^2 := by
    have e := (hEval x hx).symm
    rw [eval_one,mul_one,HK,eval_C] at e
    simpa only [mul_comm,mul_left_comm,mul_assoc] using e
  have kNZ : κ≠0 := by
    intro kn
    have sub : S⊆({a}:Finset K) := by
      intro x hx
      have e := matchUp x hx
      rw [kn,zero_mul,zero_mul] at e
      exact Finset.mem_singleton.mpr (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (support x hx).2.2))
    have bad := Finset.card_le_card sub
    rw [Finset.card_singleton] at bad
    omega
  refine ⟨κ,kNZ,matchUp,fun P pd=>?_⟩
  obtain ⟨V,Vd,rep,ve⟩ := obtainV P pd
  have eq : V=C κ*P := equal_poly_of_natDegree_lt_finite_grid S (by omega)
    (by have b := natDegree_mul_le (p:=C κ) (q:=P); rw [natDegree_C,zero_add] at b; omega)
    (fun x hx=>by
      rw [eval_mul]
      have read := product P pd V ve x hx
      rwa [HK] at read)
  rw [rep,eq]

#print axioms missing_model_quadratic_lifts_canonical

end RKResearch.Certified.Graded.ERK12
end
