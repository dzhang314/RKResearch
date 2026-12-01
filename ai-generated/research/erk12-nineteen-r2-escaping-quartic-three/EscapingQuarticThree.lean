module

public import Init

@[expose] public section

namespace RKResearch.ERK12.EscapingQuarticThree

theorem two_actual_input_marks :
    3+1=4 ∧ 3+2=5 ∧ 4+1=5 := by decide
theorem primitive_budget (d : Nat) (h : d ≤ 1) :
    2+d≤3 ∧ 2+d+1≤4 := by omega
theorem multiplicities_exceed_primitive :
    4<2+2+1 := by decide
theorem rank_gain_conflict : ¬(2+2≤3) := by decide

end RKResearch.ERK12.EscapingQuarticThree
