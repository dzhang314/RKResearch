module
public import ERK12NativeTwoCompletionPrimitive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A sole linear constraint on anchored scalar input cannot pay two
distinct nonzero consecutive physical completions, when the second
uses only the additional zero of the first scalar input read. -/
theorem anchored_two_completion_constraint_impossible {a b : K}
    (a0 : a≠0) (b0 : b≠0) (different : b≠a) (Λ : K[X] →ₗ[K] K)
    (first : ∀ f : K[X],f.natDegree≤5 → f.eval 0=0 → Λ f=0 → (primitive f).eval a=0)
    (second : ∀ f : K[X],f.natDegree≤5 → f.eval 0=0 → Λ f=0 →
      f.eval a=0 → (primitive f).eval b=0) :
    False := by
  obtain ⟨f,fd,f0,fa,F0,Fb⟩ := anchored_two_completion_separator a0 b0 different
  have goodD : f.natDegree≤5 := fd.trans (by decide)
  have need : Λ f=0 := by
    by_contra off
    let x : K[X] := monomial 1 1
    let q := Λ f • x-Λ x • f
    have qd : q.natDegree≤5 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_smul_le _ _).trans ((natDegree_monomial_le _).trans (by decide)))
        ((natDegree_smul_le _ _).trans goodD)
    have q0 : q.eval 0=0 := by
      simp [q,x,f0]
    have hit : Λ q=0 := by
      simp only [q,map_sub,map_smul,smul_eq_mul]
      ring
    have pay := first q qd q0 hit
    simp only [q,map_sub,map_smul,eval_sub,eval_smul,smul_eq_mul,F0,mul_zero,sub_zero] at pay
    have xNZ : (primitive x).eval a≠0 := by
      dsimp only [x]
      rw [primitive_monomial,eval_monomial]
      change ((1:K)/2)*a^2≠0
      exact mul_ne_zero (div_ne_zero one_ne_zero (by norm_num)) (pow_ne_zero _ a0)
    exact mul_ne_zero off xNZ pay
  exact Fb (second f goodD f0 need fa)

#print axioms anchored_two_completion_constraint_impossible

end
end RKResearch.Certified.Graded.ERK12
end
