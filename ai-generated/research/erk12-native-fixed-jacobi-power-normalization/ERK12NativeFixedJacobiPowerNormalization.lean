module
public import ERK12NativeNonzeroReadSmallFlagProfile
public import ERK12NativeFixedCompletionJacobi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- At degree one, the nonzero-top profile has one of exactly
three possible Jacobi exponents. The double unit-end anchor
proves n>=2 before removing its square. -/
theorem fixed_jacobi_small_flag_normalize
    {M : Finset K} (five : M.card=5) {R : K[X]} (Rd : R.natDegree ≤ 2)
    {k : K} (k0 : k ≠ 0) {n : ℕ} (n4 : n ≤ 4)
    (shape : ∀ x ∈ M,(1-x)^2*R.eval x=k*(x-1)^n) :
    ∃ d : ℕ,d ≤ 2 ∧ R=C k*(X-C (1:K))^d := by
  let W : K[X] := X-C 1
  have Wd : W.natDegree=1 := natDegree_X_sub_C _
  have Gd : (W^2*R).natDegree ≤ 4 := by
    have w2 : (W^2).natDegree=2 := by rw [natDegree_pow,Wd,mul_one]
    exact natDegree_mul_le.trans (by omega)
  have Hd : (C k*W^n).natDegree ≤ 4 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow,Wd,mul_one]
    exact n4
  have eq : W^2*R=C k*W^n := by
    apply equal_poly_of_natDegree_lt_finite_grid M (Gd.trans_lt (by omega)) (Hd.trans_lt (by omega))
    intro x hx
    have h := shape x hx
    have p : (x-1)^2=(1-x)^2 := by ring
    simpa only [W,eval_mul,eval_pow,eval_sub,eval_X,eval_C,p] using h
  have n2 : 2 ≤ n := by
    by_contra bad
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · have r := congrArg (fun P : K[X]=>P.eval 1) eq
      change (W^2*R).eval 1=(C k*W^0).eval 1 at r
      simp only [W,pow_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_one,
        sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_one] at r
      exact k0 r.symm
    · have r := congrArg (fun P : K[X]=>P.derivative.eval 1) eq
      change (W^2*R).derivative.eval 1=(C k*W^1).derivative.eval 1 at r
      simp only [W,pow_one,derivative_mul,derivative_pow,derivative_sub,derivative_X,
        derivative_C,sub_zero,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_one,
        sub_self,show 2-1=(1:ℕ) by decide,pow_one,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,mul_one,zero_add,add_zero] at r
      exact k0 r.symm
  refine ⟨n-2,by omega,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (1:K)))
  change W^2*R=W^2*(C k*W^(n-2))
  calc
    _ = C k*W^n := eq
    _ = _ := by
      have powers : W^n=W^2*W^(n-2) := by rw [←pow_add,show 2+(n-2)=n by omega]
      rw [powers]
      ring

#print axioms fixed_jacobi_small_flag_normalize
end
end RKResearch.Certified.Graded.ERK12
end
