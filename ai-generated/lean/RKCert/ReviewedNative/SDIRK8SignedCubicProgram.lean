module

public import RKCert.ReviewedNative.GradedActualSignedWords
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords

/-! In these lists P is the forward letter A and Q is C−I. As
functions of the original row, their adjoints are Aᵀ and −Y, with
Y=I−C. No division by an output weight and no transposed tableau order
assumption occur. -/
variable (K : Type*) [Field K]

def firstTerms : List (K×List (Letter K)) := [(1,[.hop 0]),(1,[.mark 1])]
def secondTerms : List (K×List (Letter K)) :=
  [(-2,[.hop 0,.mark 1]),(-1,[.mark 1,.mark 1])]
def cubicTerms : List (K×List (Letter K)) :=
  [(2,[.hop 0,.mark 1,.mark 1]),(1,[.hop 0,.hop 0,.mark 1]),(-1,[.mark 1,.hop 0,.mark 1])]

variable {K}
variable {I : Type*} [Fintype I] [CharZero K] {A : Matrix I I K} {b : I→K}

theorem term_membership (o : HasOrder 8 A b) :
    combination A b (firstTerms K)∈silentRows A 6 ∧
    combination A b (secondTerms K)∈silentRows A 5 ∧
    combination A b (cubicTerms K)∈silentRows A 4 := by
  refine ⟨combo_silent o _ (by decide) ?_ ?_,combo_silent o _ (by decide) ?_ ?_,
    combo_silent o _ (by decide) ?_ ?_⟩
  · intro u hu
    simp only [firstTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> exact Nat.le_refl 8
  · intro n pos top
    interval_cases n <;> norm_num [firstTerms,scalarCombo,model]
  · intro u hu
    simp only [secondTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> exact Nat.le_refl 8
  · intro n pos top
    interval_cases n <;> norm_num [secondTerms,scalarCombo,model]
  · intro u hu
    simp only [cubicTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> exact Nat.le_refl 8
  · intro n pos top
    interval_cases n <;> norm_num [cubicTerms,scalarCombo,model]

theorem first_row_law {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (o : HasOrder 8 A b)
    (width : s≤10) (low : A.IsLowerTriangular) (live : ∀ i,A i i≠0) :
    combination A b (firstTerms K)=0 := by
  have hz := (rank_eight_silent o width low live).1
  have z := (term_membership o).1
  rwa [Submodule.finrank_eq_zero.mp hz] at z

end RKResearch.Certified.Graded.RearRead
