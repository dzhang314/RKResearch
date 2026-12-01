module

public import Init

@[expose] public section

namespace RKResearch.ERK12.TwoPortChronology

theorem raw_axis_interval (g : Nat) (initial : 4 ≤ g)
    (room : g - 4 ≤ 1) : g = 4 ∨ g = 5 := by omega

theorem first_bank_pays_all_advances :
    2+1=3 ∧ 3+1=4 ∧ 4+1=5 ∧ 3+2=5 := by decide

theorem no_linear_alias_on_four_labels (d : Nat) (h : d ≤ 1) :
    d+2 ≤ 3 := by omega

theorem first_fresh_coefficients :
    (2*6-6*4+4*3 : Int)=0 ∧ (2-3 : Int) = -1 := by decide

end RKResearch.ERK12.TwoPortChronology
