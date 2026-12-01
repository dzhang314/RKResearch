module

public import Init

@[expose] public section

namespace RKResearch.ERK12.ThreeLabelStationaryRadau

theorem first_shift_weighted_budget : 12 - 1 = 11 := by decide
theorem twice_shift_weighted_budget : 12 - 2 = 10 := by decide
theorem fourth_word_actual_cost : 2 + 4 = 6 := by decide

theorem three_cost_counts (d : Nat) (hd : d ≤ 3) : 2 + d ≤ 5 := by omega

theorem terminal_read_budget (j : Nat) (hj : j ≤ 1) :
    9 + (j + 1) ≤ 11 := by omega

theorem exact_weighted_fourth_denominator : 3 * 4 * 5 * 6 = 360 := by decide

theorem possible_sixth_ranks (r : Nat) (hl : 7 ≤ r) (hu : r ≤ 19 - 11) :
    r = 7 ∨ r = 8 := by omega

theorem exhausted_terminal_slot (t : Nat) (ht : t = 16 ∨ t = 17) (hh : t ≠ 17) :
    t = 16 := by omega

end RKResearch.ERK12.ThreeLabelStationaryRadau
