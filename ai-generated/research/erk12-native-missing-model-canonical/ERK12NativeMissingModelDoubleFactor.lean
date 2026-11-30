module
public import RKCert.NodalPrimitive
public import ERKNativeFinitePolynomialMultiplier

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
variable {K : Type*} [Field K]

/-- A measured missing model kills value and differentiated
read there. The double-origin anchor lets one factor the
remaining degree-four interpolant at that nonzero model. -/
theorem double_anchor_missing_model_extract {γ : K} (γ0 : γ≠0) (U : K[X])
    (degree : U.natDegree≤4)
    (v : ((X:K[X])^2*U).eval γ=0)
    (d : (((X:K[X])^2*U).derivative).eval γ=0) :
    ∃ V : K[X],V.natDegree≤2 ∧ U=(X-C γ)^2*V := by
  have uv : U.eval γ=0 := by
    rw [eval_mul,eval_pow,eval_X] at v
    exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ γ0)
  have ud : U.derivative.eval γ=0 := by
    rw [derivative_mul,eval_add,eval_mul,eval_mul,uv,mul_zero,zero_add,eval_pow,eval_X] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ γ0)
  by_cases U0 : U=0
  · exact ⟨0,by simp,by simp [U0]⟩
  · have sq : (X-C γ)^2 ∣ U := (le_rootMultiplicity_iff U0).mp
      ((one_lt_rootMultiplicity_iff_isRoot U0).mpr ⟨uv,ud⟩)
    obtain ⟨V,rep⟩ := sq
    have V0 : V≠0 := fun e=>U0 (by rw [rep,e,mul_zero])
    have n : ((X-C γ)^2).natDegree=2 := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have p : ((X-C γ)^2:K[X])≠0 := pow_ne_zero _ (X_sub_C_ne_zero γ)
    have bound : V.natDegree≤2 := by
      rw [rep,natDegree_mul p V0,n] at degree
      omega
    exact ⟨V,bound,rep⟩

#print axioms double_anchor_missing_model_extract

end RKResearch.Certified.Graded.ERK12
end
