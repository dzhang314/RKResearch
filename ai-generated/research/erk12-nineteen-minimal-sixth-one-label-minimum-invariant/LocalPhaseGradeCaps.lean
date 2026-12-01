module

public import Init

@[expose] public section

namespace RKResearch.ERK12.LocalPhaseGradeCaps

theorem support_cap (n r : Nat) (hlo : n ≤ r+2) (hiso : r ≤ n/2) :
    n ≤ 4 := by omega

theorem two_grade_five_factors (a b rest : Nat)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (ht : a+b+rest ≤ 11) :
    a ≤ 6 ∧ b ≤ 6 := by omega

theorem true_phase_payments :
    1+5+5=11 ∧ 2+4+4≤11 ∧ 1+10=11 ∧ 2+9=11 := by decide

end RKResearch.ERK12.LocalPhaseGradeCaps
