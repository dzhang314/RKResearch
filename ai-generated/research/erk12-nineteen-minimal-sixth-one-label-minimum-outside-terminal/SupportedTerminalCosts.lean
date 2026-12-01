module

public import Init

@[expose] public section

namespace RKResearch.ERK12.SupportedTerminalCosts

theorem support_is_pair (n : Nat) (hn : 2≤n) (h : n-1≤n/2) :
    n=2 := by omega

theorem true_advance_costs :
    1+10=11 ∧ 2+9=11 ∧ 5+5=10 ∧ 19-1=18 ∧ 6-5=1 := by decide

end RKResearch.ERK12.SupportedTerminalCosts
