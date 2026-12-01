module

public import Init

@[expose] public section

namespace RKResearch.ERK12.TwoLabelCubicFactor

theorem paid_head_grades :
    3+3=6 ∧ 4+4+3=11 ∧ 3+4+3≤11 ∧ 4+6≤11 ∧ 7+4=11 :=
  by decide

theorem true_factor_input_grades :
    3+1=4 ∧ 3+2=5 ∧ 4+1=5 ∧ 5+1=6 := by decide

theorem minimum_head_count (d n : Nat) (hm : d+4 ≤ n) (hs : n ≠ d+4) :
    d+5 ≤ n := by omega

theorem eight_roots_exhaust_degree (n d : Nat) (hn : 8 ≤ n) (hd : d ≤ 7) :
    d < n := by omega

theorem retained_noninvariant_budget :
    8+2+5=15 ∧ 19-5=14 ∧ 7-6=1 := by decide

theorem extra_zero_available (n : Nat) (hn : 7 ≤ n) : 8 ≤ n+1 := by omega

end RKResearch.ERK12.TwoLabelCubicFactor
