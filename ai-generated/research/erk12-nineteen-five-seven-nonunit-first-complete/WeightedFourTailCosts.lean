module

public import Init

@[expose] public section

namespace RKResearch.ERK12.WeightedFourTailCosts

theorem actual_weighted_budgets :
    6+3=9 ∧ 7+2=9 ∧ 1+9=10 ∧ 5+5=10 ∧ 12-(5-5)-1=11 := by decide

theorem one_clock_factors (j : Nat) (hj : j≤2) :
    1+(2-j)+1=4-j ∧ 2+(2-j)+1=5-j := by omega

theorem equal_first_gaps_impossible
    (u₀ u₁ a : Int)
    (h₀ : u₀=4-a) (h₁ : u₁=3-a) (e₀ : u₀=0) (e₁ : u₁=0) :
    False := by omega

theorem actual_twelve_cut (r : Nat) (hr : r≤5) :
    12-(5-r)-1=6+r := by omega

theorem actual_three_successors (n active : Nat)
    (hn : n≤3) (ha : active≤n) (h₁ : 1≤active) :
    n-active≤2 := by omega

theorem pure_refund (d : Nat) (hd : 1≤d) (h : 5≤5-d) :
    False := by omega

end RKResearch.ERK12.WeightedFourTailCosts
