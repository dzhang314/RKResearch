module

public import Init

@[expose] public section

namespace RKResearch.ERK12.TwoLabelCyclicQuotient

theorem full_rank_dispatch (l2 l3 l4 : Nat)
    (hk : 2 ≤ l2) (g23 : l2+1 ≤ l3) (g34 : l3+1 ≤ l4)
    (g45 : l4+1 ≤ 6) (h : ¬(l2=2 ∧ l3=3)) :
    (l2=2 ∨ l2=3) ∧ l3=4 ∧ l4=5 := by omega

theorem two_copy_payments :
    1+5+5=11 ∧ 2+9=11 ∧ 3+4+4=11 ∧ 11<3+4+5 := by decide

theorem first_fold_reads_next_grade (child : Nat) (h : child+1 ≤ 10) :
    child ≤ 9 := by omega

theorem second_fold_reads_next_grade (child : Nat) (h : child+1 ≤ 5) :
    child ≤ 4 := by omega

theorem raw_isotropy_count (n : Nat) (h : n-1 ≤ n/2) : n ≤ 2 :=
  by omega

theorem enough_original_ordinals (folds : Nat) (h : folds ≤ 3) :
    9 ≤ 17 ∧ 6 ≤ 17-folds := by omega

theorem grade_three_alias_denominators :
    (4*3 : Int)=12 ∧ (2*6 : Int)=12 := by decide

end RKResearch.ERK12.TwoLabelCyclicQuotient
