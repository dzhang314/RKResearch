module

public import Init

@[expose] public section

namespace RKResearch.ERK12.FiveSevenLocalProductCosts

theorem small_factor_remainder (a b : Nat)
    (ha : 2≤a) (h : a+b≤11) : b≤9 := by omega

theorem two_large_factors_impossible (a b : Nat)
    (ha : 6≤a) (hb : 6≤b) : 11<a+b := by omega

theorem support_and_phase_rank (n f k : Nat)
    (h₁ : n=k+2) (h₂ : 3≤f) (h₃ : k≤5-f) : n≤4 := by omega

theorem genuine_caps :
    1+4+6=11 ∧ 1+5+5=11 ∧ 2+9=11 ∧ 1+10=11 := by decide

end RKResearch.ERK12.FiveSevenLocalProductCosts
