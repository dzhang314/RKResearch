module

public import Init

@[expose] public section

namespace RKResearch.ERK12.InvariantComplementCosts

theorem actual_early_reveals (m r : Nat) (hm : m≤2) (hr : r≤5) :
    8+r≤16-m-(5-r)-1 := by omega

theorem graph_rank (k r : Nat) (hk : 1≤k) (h : k+r=6) :
    (k-1)+r=5 ∧ k+(r+1)=7 := by omega

theorem true_last_advance (m : Nat) (hm : m≤3) :
    m+1≤5 ∧ m+2≤6 := by omega

end RKResearch.ERK12.InvariantComplementCosts
