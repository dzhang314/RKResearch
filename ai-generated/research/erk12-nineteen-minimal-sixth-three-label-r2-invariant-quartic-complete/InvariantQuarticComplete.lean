module

public import Init

@[expose] public section

namespace RKResearch.ERK12.InvariantQuarticComplete

theorem exact_product_graded : 4 + 4 = 8 ∧ 3 + 8 = 11 := by decide

theorem real_isotropy_count (n : Nat) (h : n-1 ≤ n/2) : n≤2 := by omega

theorem active_raw_options (n : Nat) (hp : 1≤n) (hi : n≤2) :
    n=1 ∨ n=2 := by omega

theorem ranks_stall (j r : Nat) (hj : j=5 ∨ j=6)
    (hInitial : r=j-1) : r<j := by omega

end RKResearch.ERK12.InvariantQuarticComplete
