module
public import ERK12NativeFixedCompletionJacobi
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Exact endpoint Taylor reads of the monic fixed quintic. -/
theorem fixed_completion_jacobi_endpoint_values :
    let D := fixedCompletionD (K:=K)
    D.eval 1=(1/132:K) ∧ D.derivative.eval 1=(20/132:K) ∧
      D.derivative.derivative.eval 1=(240/132:K) := by
  dsimp only
  repeat' apply And.intro
  all_goals
    norm_num [fixedCompletionD,fixedCompletionLower,derivative_add,derivative_sub,derivative_neg,
      derivative_C_mul,derivative_X_pow,derivative_X,derivative_C,eval_add,eval_sub,eval_mul,
      eval_pow,eval_X,eval_C,eval_neg]
    <;> ring

/-- Endpoint subtraction makes the three Jacobi reciprocal
powers honest degree-four anchored lifts. The T polynomials
are 0, 20 and 180−160 X; there is no modular certificate. -/
theorem fixed_jacobi_reciprocal_power_quotient (d : ℕ) (small : d ≤ 2) :
    ∃ T U : K[X], T.natDegree ≤ 1 ∧ U.natDegree ≤ 4 ∧
      (X-C (1:K))^d*U=(fixedCompletionD (K:=K)).derivative-T*fixedCompletionD := by
  let D := fixedCompletionD (K:=K)
  have Dd : D.natDegree=5 := fixed_completion_D_degree
  have dD : D.derivative.natDegree ≤ 4 :=
    (natDegree_derivative_le D).trans (by rw [Dd])
  obtain ⟨v0,v1,v2⟩ := fixed_completion_jacobi_endpoint_values (K:=K)
  change D.eval 1=(1/132:K) at v0
  change D.derivative.eval 1=(20/132:K) at v1
  change D.derivative.derivative.eval 1=(240/132:K) at v2
  let W : K[X] := X-C 1
  have Wd : W.natDegree=1 := natDegree_X_sub_C _
  have Wn : W ≠ 0 := X_sub_C_ne_zero _
  have wd (T : K[X]) (Td : T.natDegree ≤ 1) (p : ℕ) (Tc : T.natDegree+5 ≤ p+4)
      (dle : 4≤p+4) {U : K[X]} (e : W^p*U=D.derivative-T*D) :
      U.natDegree≤4 := by
    by_cases u : U=0
    · simp [u]
    have degR : (D.derivative-T*D).natDegree≤p+4 := (natDegree_sub_le _ _).trans
      (max_le (dD.trans dle) (natDegree_mul_le.trans (by rw [Dd]; exact Tc)))
    rw [←e,natDegree_mul (pow_ne_zero _ Wn) u,natDegree_pow,Wd,mul_one] at degR
    omega
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
  · refine ⟨0,D.derivative,by simp,dD,?_⟩
    change W^0*D.derivative=D.derivative-0*D
    simp
  · let T := C (20:K)
    let N := D.derivative-T*D
    have n0 : N.IsRoot 1 := by
      change N.eval 1=0
      simp only [N,T,eval_sub,eval_mul,eval_C,v1,v0]
      ring
    obtain ⟨U,e⟩ := dvd_iff_isRoot.mpr n0
    have eq : W^1*U=D.derivative-T*D := by simpa only [pow_one] using e.symm
    have Td : T.natDegree=0 := natDegree_C _
    exact ⟨T,U,Td.trans_le (by decide),wd T (Td.trans_le (by decide)) 1
      (by rw [Td]) (by decide) eq,eq⟩
  · let T : K[X] := C 180-C 160*X
    let N := D.derivative-T*D
    have Td : T.natDegree≤1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have n0 : N.IsRoot 1 := by
      change N.eval 1=0
      simp only [N,T,eval_sub,eval_mul,eval_C,eval_X,v1,v0]
      ring
    have nd0 : N.derivative.eval 1=0 := by
      simp only [N,derivative_sub,derivative_mul,v2,eval_sub,eval_add,eval_mul,v0,v1,
        T,derivative_C,derivative_X,zero_mul,mul_zero,zero_add,sub_zero,add_zero,one_mul,mul_one,
        eval_X,eval_C,eval_zero]
      ring
    obtain ⟨V,rep⟩ := dvd_iff_isRoot.mpr n0
    have vRoot : V.IsRoot 1 := by
      change V.eval 1=0
      have q := congrArg (fun P : K[X]=>P.derivative.eval 1) rep
      change N.derivative.eval 1=((X-C (1:K))*V).derivative.eval 1 at q
      simp only [nd0,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
        eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_one,sub_self,one_mul,zero_mul,add_zero] at q
      exact q.symm
    obtain ⟨U,vrep⟩ := dvd_iff_isRoot.mpr vRoot
    have eq : W^2*U=D.derivative-T*D := by
      change W^2*U=N
      rw [rep,vrep,sq]
      dsimp only [W]
      ring
    exact ⟨T,U,Td,wd T Td 2 (by omega) (by decide) eq,eq⟩

#print axioms fixed_completion_jacobi_endpoint_values
#print axioms fixed_jacobi_reciprocal_power_quotient
end
end RKResearch.Certified.Graded.ERK12
end
