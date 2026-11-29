module
public import RKCert.ReviewedNative.ERK11BudgetFiveMissingPath
public import RKCert.ReviewedNative.GradedColumns
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Literal six-row path expansion for the budget-five test -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open scoped Matrix BigOperators
variable {K : Type*} [Field K]

/-- One strict chronological step with all, and only, earlier physical donors. -/
def lowerStep (A : Fin 6 → Fin 6 → K) (v : Fin 6 → K) : Fin 6 → K :=
  ![0, A 1 0*v 0, A 2 0*v 0 + A 2 1*v 1,
     A 3 0*v 0 + A 3 1*v 1 + A 3 2*v 2,
     A 4 0*v 0 + A 4 1*v 1 + A 4 2*v 2 + A 4 3*v 3,
     A 5 0*v 0 + A 5 1*v 1 + A 5 2*v 2 + A 5 3*v 3 + A 5 4*v 4]

def run (A : Fin 6 → Fin 6 → K) : ℕ → (Fin 6 → K) → Fin 6 → K
  | 0,v => v
  | q+1,v => lowerStep A (run A q v)

def wordTap (A : Fin 6 → Fin 6 → K) (β : Fin 6 → K) (q : ℕ) (v : Fin 6 → K) : K :=
  ∑ i : Fin 6, β i * run A q v i

def wordClock (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K) (j k : ℕ) : K :=
  wordTap A β k (fun i => Y i * run A j v i)

set_option maxHeartbeats 3000000 in
theorem lowerStep_mulVec (A : Matrix (Fin 6) (Fin 6) K)
    (ha : ∀ i j, i≤j → A i j=0) (v : Fin 6 → K) :
    A *ᵥ v = lowerStep A v := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,lowerStep,ha,add_assoc]

set_option maxHeartbeats 3000000 in
theorem wordTap_top (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) :
    wordTap A β 5 v=topTerm A β v := by
  simp [wordTap,run,lowerStep,topTerm,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 3000000 in
theorem wordTap_penultimate (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) :
    wordTap A β 4 v=penultimate A β v := by
  simp [wordTap,run,lowerStep,penultimate,fourTerm,skipOne,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 3000000 in
theorem wordClock_four (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K) (a : Fin 5) :
    wordClock A β v Y a.val (4-a.val)=clockedFour A β v Y a := by
  fin_cases a <;>
    simp [wordClock,wordTap,run,lowerStep,clockedFour,fourTerm,skipOne,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 3000000 in
theorem wordClock_three (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K) (a : Fin 4) :
    wordClock A β v Y a.val (3-a.val)=clockedThree A β v Y a := by
  fin_cases a <;>
    simp [wordClock,wordTap,run,lowerStep,clockedThree,threeTerm,threePath,Fin.sum_univ_succ] <;> ring

/-- The no-top case with the actual `A`, `Y`, and `A` chronological
word actions, rather than assuming a path enumerator outside Lean. -/
theorem wordTap_penultimate_zero_of_top_zero (A : Fin 6 → Fin 6 → K)
    (β v Y : Fin 6 → K) (κ : Fin 4 → K) (last : β 5 ≠ 0)
    (top : wordTap A β 5 v=0)
    (paid4 : ∀ a : Fin 5, wordClock A β v Y a.val (4-a.val)=0)
    (paid3 : ∀ a : Fin 4, wordClock A β v Y a.val (3-a.val)=κ a*wordTap A β 4 v)
    (live : ∀ a, κ a ≠ 0) : wordTap A β 4 v=0 := by
  rw [wordTap_top] at top
  simp only [wordClock_four] at paid4
  simp only [wordClock_three,wordTap_penultimate] at paid3
  rw [wordTap_penultimate]
  exact penultimate_eq_zero_of_top_eq_zero A β v Y κ last top paid4 paid3 live

end RKResearch.Certified.Graded.ERK11BudgetFive
