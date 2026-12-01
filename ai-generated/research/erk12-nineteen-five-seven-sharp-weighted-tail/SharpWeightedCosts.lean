module

public import Init

@[expose] public section

namespace RKResearch.ERK12.SharpWeightedCosts

theorem actual_drop_ranks :
    19-2=17 ∧ 14-1=13 ∧ 17-13=4 ∧ 4+6=10 := by decide

theorem genuine_row_cost (d : Nat) (h : 2≤d) : 3≤d+1 := by omega

end RKResearch.ERK12.SharpWeightedCosts
