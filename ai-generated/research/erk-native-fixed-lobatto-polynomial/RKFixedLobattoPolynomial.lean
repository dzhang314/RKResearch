module

public import RKFixedLobattoDoubling
public import RKCert.ReviewedNative.WeightedClockBand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact fixed Lobatto hulls for numerical clock tests -/
namespace RKResearch.Certified.Graded.FixedLobattoDoubling

open Polynomial
open scoped BigOperators Classical
noncomputable section

variable (K : Type*) [Field K]

def interiorCoefficients : Fin 6→K := ![-1,20,-120,300,-330,132]

def interiorPolynomial : K[X] := ofFn 6 (interiorCoefficients K)

def forwardModelPolynomial : K[X] := X*interiorPolynomial K

def reflectedMixedPolynomial : K[X] := (X-1)*interiorPolynomial K

theorem interior_polynomial_eval (x : K) : (interiorPolynomial K).eval x=interiorQuintic x := by
  rw [interiorPolynomial,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [interiorCoefficients,interiorQuintic] <;> ring

theorem interior_degree_le : (interiorPolynomial K).natDegree≤5 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (n:=6) (by decide) (interiorCoefficients K))

theorem forward_model_eval (x : K) :
    (forwardModelPolynomial K).eval x=x*interiorQuintic x := by
  rw [forwardModelPolynomial,eval_mul,eval_X,interior_polynomial_eval]

theorem reflected_mixed_eval (x : K) :
    (reflectedMixedPolynomial K).eval x=(x-1)*interiorQuintic x := by
  rw [reflectedMixedPolynomial,eval_mul,eval_sub,eval_X,eval_one,interior_polynomial_eval]

theorem forward_model_degree_le : (forwardModelPolynomial K).natDegree≤6 :=
  natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤1) (interior_degree_le K)

theorem reflected_mixed_degree_le : (reflectedMixedPolynomial K).natDegree≤6 := by
  have hx : (X:K[X]).natDegree≤1 := by simp
  have h1 : (1:K[X]).natDegree≤1 := by simp
  exact natDegree_mul_le_of_le (natDegree_sub_le_of_le hx h1) (interior_degree_le K)

theorem forward_model_ne_zero : forwardModelPolynomial K≠0 := by
  have e : (forwardModelPolynomial K).eval 1=1 := by rw [forward_model_eval]; norm_num [interiorQuintic]
  intro z
  rw [z,eval_zero] at e
  exact zero_ne_one e

theorem reflected_mixed_ne_zero : reflectedMixedPolynomial K≠0 := by
  have e : (reflectedMixedPolynomial K).eval 0=1 := by rw [reflected_mixed_eval]; norm_num [interiorQuintic]
  intro z
  rw [z,eval_zero] at e
  exact zero_ne_one e

#print axioms interior_polynomial_eval
#print axioms forward_model_degree_le
#print axioms reflected_mixed_ne_zero

end
end RKResearch.Certified.Graded.FixedLobattoDoubling
end
