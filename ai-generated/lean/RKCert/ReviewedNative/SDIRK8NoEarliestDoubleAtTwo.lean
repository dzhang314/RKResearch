module

public import RKCert.ReviewedNative.SDIRK8TrueSecondHeight
public import RKCert.ReviewedNative.SDIRK8TwoDistinctNative

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile IntegralWord.LocalRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- On the original ten-row depth-seven alternative the *first* doubled
height cannot be two. This rules out four of the fifteen pairs without
assuming the order-nine model, real positivity, or nonzero early weights. -/
theorem no_earliest_two (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) :
    ∃ m e : Fin 6, m<e ∧ m.val≠1 ∧
      (forwardProfile short).SplitClock (nodes A) (m.val+1) ∧
      (forwardProfile short).SplitClock (nodes A) (e.val+1) ∧
      ∀ r,r<8 → (forwardProfile short).census r=occupants (m.val+1) (e.val+1) r := by
  let D:=forwardProfile short
  obtain ⟨_,_,m,e,lt,sm,se,counts⟩:=two_distinct_in_profile o
    (by simpa only [Fintype.card_fin] using width) g nz short D
  refine ⟨m,e,lt,?_,sm,se,counts⟩
  intro bad
  have ord : m.val<e.val:=lt
  have neE : e≠0:=by
    intro hz
    rw [hz] at ord
    exact Nat.not_lt_zero _ ord
  obtain ⟨z,source⟩:=D.one_census (show D.census 0=1 by
    rw [counts 0 (by decide)]
    simp [occupants])
  obtain ⟨y,first⟩:=D.one_census (show D.census 1=1 by
    rw [counts 1 (by decide),bad]
    simp [occupants,neE])
  obtain ⟨i,j,ai,li,aj,lj,n⟩:=sm
  have a:=second_clock_twice o width low g nz hd short source first ai (li.trans (by omega))
  have c:=second_clock_twice o width low g nz hd short source first aj (lj.trans (by omega))
  exact n (by linear_combination a-c)

end RKResearch.Certified.Graded.CubicReads
