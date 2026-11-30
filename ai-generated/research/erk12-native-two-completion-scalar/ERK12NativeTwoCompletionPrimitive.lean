module
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def completionProbeOne (a : K) : K[X] :=
  monomial 2 1-monomial 1 a

def completionProbeTwo (a : K) : K[X] :=
  monomial 3 1-monomial 2 a

theorem primitive_completion_two_read_det (a b : K) :
    (24:K)*((primitive (completionProbeOne a)).eval a*
      (primitive (completionProbeTwo a)).eval b-
      (primitive (completionProbeTwo a)).eval a*
      (primitive (completionProbeOne a)).eval b) =
      -(a^3*b^2*(b-a)^2) := by
  simp only [completionProbeOne,completionProbeTwo,map_sub,primitive_monomial,
    eval_sub,eval_monomial,Nat.cast_ofNat,Nat.reduceAdd]
  field_simp
  <;> ring

private theorem completionProbeOne_natDegree (a : K) : (completionProbeOne a).natDegree≤3 := by
  unfold completionProbeOne
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_monomial_le _).trans (by decide))
    ((natDegree_monomial_le _).trans (by decide))

private theorem completionProbeTwo_natDegree (a : K) : (completionProbeTwo a).natDegree≤3 := by
  unfold completionProbeTwo
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_monomial_le _) ((natDegree_monomial_le _).trans (by decide))

/-- There is a literal low-degree anchored polynomial with zero
input read at a and zero primitive read at a, but nonzero primitive
read at any other nonzero b. No model-grid assumptions are needed. -/
theorem anchored_two_completion_separator {a b : K} (a0 : a≠0) (b0 : b≠0) (ne : b≠a) :
    ∃ f : K[X], f.natDegree≤3 ∧ f.eval 0=0 ∧ f.eval a=0 ∧
      (primitive f).eval a=0 ∧ (primitive f).eval b≠0 := by
  let u := completionProbeOne a
  let v := completionProbeTwo a
  let f := (primitive u).eval a • v-(primitive v).eval a • u
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_smul_le _ _).trans (completionProbeTwo_natDegree a))
      ((natDegree_smul_le _ _).trans (completionProbeOne_natDegree a))
  · simp [f,u,v,completionProbeOne,completionProbeTwo]
  · simp only [f,u,v,completionProbeOne,completionProbeTwo,eval_sub,eval_monomial,
      eval_smul,smul_eq_mul]
    ring
  · simp only [f,map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul]
    ring
  · intro h
    have e := primitive_completion_two_read_det a b
    have z : (primitive f).eval b = (primitive u).eval a*(primitive v).eval b-
      (primitive v).eval a*(primitive u).eval b := by
      simp only [f,map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul]
    rw [h] at z
    change (24:K)*((primitive u).eval a*(primitive v).eval b-
      (primitive v).eval a*(primitive u).eval b) = -(a^3*b^2*(b-a)^2) at e
    rw [←z,mul_zero] at e
    apply neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ a0) (pow_ne_zero _ b0))
      (pow_ne_zero _ (sub_ne_zero.mpr ne)))
    exact e.symm

#print axioms primitive_completion_two_read_det
#print axioms anchored_two_completion_separator

end
end RKResearch.Certified.Graded.ERK12
end
