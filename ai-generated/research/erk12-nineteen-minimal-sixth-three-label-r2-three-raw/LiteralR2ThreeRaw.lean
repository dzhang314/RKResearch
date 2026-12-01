module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LiteralR2ThreeRaw

theorem forward_and_paid_ranks :
    5-2=3 ∧ 2+2=4 ∧ 3+1=4 ∧ 3+4=7 := by decide
theorem true_grade_three_rank : 4+2=6 := by decide
theorem first_five_full (k rank : Nat) (hk : k ≤ 1) (h : rank+k=6)
    (hr : rank≤5) : k=1 ∧ rank=5 := by omega
theorem actual_early_positions (j : Nat) (hj : 15<j) :
    2<j ∧ 3<j ∧ 4<j ∧ 5<j ∧ 6<j := by omega
theorem one_raw_label_increment (k : Nat) (hk : k≤1) :
    3+k=3 ∨ 3+k=4 := by omega

end RKResearch.ERK12.LiteralR2ThreeRaw
