module

public import Init

@[expose] public section

namespace RKResearch.ERK12.TrailingPureRefundCosts

theorem at_most_two_trailing (k n : Nat) (hs : n+k=16) (hf : 14≤n) :
    k≤2 := by omega

theorem two_spill_cuts (k r : Nat) (h : r+k≤5) :
    (12-k)-(5-r-k)-1=6+r := by omega

theorem paid_degrees_and_literal_widths :
    19-2=17 ∧ 17-1=16 ∧ 6+3=9 ∧ 7+2=9 ∧ 1+9=10 := by decide

theorem previous_pure_is_needed (d : Nat) (hd : 1≤d) :
    ¬ 5≤5-d := by omega

end RKResearch.ERK12.TrailingPureRefundCosts
