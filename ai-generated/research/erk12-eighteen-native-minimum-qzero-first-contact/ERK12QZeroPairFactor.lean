module
public import ERK12QZeroGradeSevenAliasBasis
import Mathlib.Algebra.Polynomial.Div

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

/-- Equal nominal levels on two unequal actual amplitudes identify both
the nominal scalar and the common head multiplier at that clock. -/
theorem independent_completion_pair_zero {u v s h : K} (separate : u≠v)
    (readU : s=h*u) (readV : s=h*v) :
    s=0 ∧ h=0 := by
  have z : h*(u-v)=0 := by rw [mul_sub,←readU,←readV,sub_self]
  have zh := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr separate)
  exact ⟨by rw [readU,zh,zero_mul],zh⟩

theorem independent_completion_sum_pair_zero {u v s h : K} (separate : u≠v)
    (readU : s+h*u=0) (readV : s+h*v=0) :
    s=0 ∧ h=0 := by
  have pull (x : K) (here : s+h*x=0) : s=(-h)*x := by
    calc
      s=(s+h*x)-h*x := (add_sub_cancel_right _ _).symm
      _=(-h)*x := by rw [here,zero_sub,neg_mul]
  obtain ⟨sz,hz⟩ := independent_completion_pair_zero separate (pull u readU) (pull v readV)
  exact ⟨sz,neg_eq_zero.mp hz⟩

/-- Every degree-at-most-two multiplier vanishing at the completed label
has a linear quotient. Neither leading coefficient is assumed nonzero. -/
theorem completion_quadratic_factor {Q : K[X]} {a : K} (degree : Q.natDegree ≤ 2)
    (root : Q.eval a=0) :
    ∃ L : K[X],L.natDegree ≤ 1 ∧ Q=(X-C a)*L := by
  obtain ⟨L,eq⟩ := dvd_iff_isRoot.mpr (show IsRoot Q a from root)
  refine ⟨L,?_,eq⟩
  by_cases z : L=0
  · simp [z]
  rw [eq,natDegree_mul (X_sub_C_ne_zero a) z,natDegree_X_sub_C] at degree
  omega

#print axioms independent_completion_pair_zero
#print axioms independent_completion_sum_pair_zero
#print axioms completion_quadratic_factor

end
end RKResearch.Certified.Graded.ERK12
end
