module
public import ERK12NativeFiveGridLiftStep
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]

def finiteClockFactors (B : Finset K) : K[X] := ∏ a ∈ B,(X-C a)

theorem finite_clock_factors_monic (B : Finset K) : (finiteClockFactors B).Monic :=
  monic_prod_X_sub_C id B

theorem finite_clock_factors_degree (B : Finset K) : (finiteClockFactors B).natDegree=B.card := by
  unfold finiteClockFactors
  rw [natDegree_prod_of_monic B (fun x : K=>X-C x) (fun x _=>monic_X_sub_C x)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]

theorem finite_clock_factors_eval_zero (B : Finset K) {a : K} (aB : a∈B) :
    (finiteClockFactors B).eval a=0 := by
  unfold finiteClockFactors
  rw [eval_prod]
  apply Finset.prod_eq_zero aB
  simp

theorem finite_clock_factors_eval_nonzero (B : Finset K) {a : K} (aB : a∉B) :
    (finiteClockFactors B).eval a≠0 := by
  unfold finiteClockFactors
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  simp only [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e=>aB (e.symm ▸ hx))

theorem finite_clock_factors_insert (B : Finset K) {a : K} (an : a∉B) :
    finiteClockFactors (insert a B)=(X-C a)*finiteClockFactors B := by
  unfold finiteClockFactors
  rw [Finset.prod_insert an]

/-- One exact vanishing factor per distinct paid clock, with no
generic leading-coefficient assumption on the output polynomial. -/
theorem finite_clock_factors_divide_paid_polynomial (B : Finset K) (P : K[X])
    {s : ℕ} (degree : P.natDegree≤B.card+s) (van : ∀ a∈B,P.eval a=0) :
    ∃ Q : K[X],Q.natDegree≤s ∧ P=finiteClockFactors B*Q := by
  by_cases empty : B=∅
  · have bd : P.natDegree≤s := by simpa [empty] using degree
    exact ⟨P,bd,by simp [empty,finiteClockFactors]⟩
  have many : 0<B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  obtain ⟨Q,e⟩ := ERK12.exact_quotient_on_full_monic_grid B (finiteClockFactors B)
    (finite_clock_factors_monic B) many (finite_clock_factors_degree B)
    (fun _ h=>finite_clock_factors_eval_zero B h) P van
  refine ⟨Q,?_,e⟩
  by_cases Qz : Q=0
  · simp [Qz]
  rw [e,natDegree_mul (finite_clock_factors_monic B).ne_zero Qz,finite_clock_factors_degree] at degree
  omega

#print axioms finite_clock_factors_divide_paid_polynomial
end
end RKResearch.Certified.Graded
end
