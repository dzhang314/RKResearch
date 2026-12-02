module

public import RKCert.ReviewedNative.ReflectedMoments

@[expose] public section

/-! # The scalar obstruction from three collinear paid reflected adjoints -/
namespace RKResearch.Certified.Graded.Reverse

variable {K : Type*} [Field K]

/-- These are the literal penultimate reads of the first three reflected
adjoints when the residual line is normalized at a live nonunit last
stage. No characteristic-zero or order assumption is needed for the
scalar conclusion itself. -/
theorem three_collinear_adjoints_penultimate
    {last pen y z a κ e : K}
    (live : last≠0) (nonunit : y≠0) (nondefect : κ≠0)
    (h0 : last*a=pen*z-κ*e)
    (h1 : 2*last*y*a=pen*z^2-κ*y*e)
    (h2 : 3*last*y^2*a=pen*z^3-κ*y^2*e) :
    a=0 ∧ (pen*z=0 ∨ z=y) ∧ (pen*z=0 → e=0) := by
  have first : last*y*a=pen*z*(z-y) := by
    linear_combination h1-y*h0
  have second : 2*last*y^2*a=pen*z*(z^2-y^2) := by
    linear_combination h2-y^2*h0
  have prod : pen*z*(z-y)^2=0 := by
    linear_combination 2*y*first-second
  have alternate : pen*z=0 ∨ z=y := by
    rcases mul_eq_zero.mp prod with z0 | diff
    · exact Or.inl z0
    · rw [pow_two] at diff
      exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp diff).elim id id))
  have az : a=0 := by
    have h : (last*y)*a=0 := by
      rcases alternate with z0 | zy
      · rwa [z0,zero_mul] at first
      · rwa [zy,sub_self,mul_zero] at first
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero live nonunit)
  refine ⟨az,alternate,?_⟩
  intro zp
  rw [az,mul_zero,zp] at h0
  have h : κ*e=0 := by linear_combination h0
  exact (mul_eq_zero.mp h).resolve_left nondefect

#print axioms three_collinear_adjoints_penultimate

end RKResearch.Certified.Graded.Reverse
