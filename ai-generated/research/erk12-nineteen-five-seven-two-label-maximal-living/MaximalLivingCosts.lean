module

public import Init

@[expose] public section

namespace RKResearch.ERK12.MaximalLivingCosts

theorem precise_actual_caps :
    5+6=11 ∧ 4+7=11 ∧ 1+4+6=11 ∧ 1+5+5=11 ∧ 2+9=11 := by decide

theorem true_local_pair (n : Nat) (hn : 2≤n) (h : n-1≤n/2) :
    n=2 := by omega

theorem two_sixth_grade_factors (a b : Nat) (ha : 6≤a) (hb : 6≤b) :
    11<a+b := by omega

end RKResearch.ERK12.MaximalLivingCosts
