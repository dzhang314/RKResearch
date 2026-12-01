module

public import Init

@[expose] public section

namespace RKResearch.ERK12.ThreeLabelMixed

theorem exact_rank_bounds :
    (19 - 5, 19 - 4, (19 - 3) + 1, (19 - 3) + 2) =
      (14, 15, 17, 18) := by decide

theorem e9_e10_dual_caps :
    (19 - 2, 19 - 1) = (17, 18) := by decide

theorem true_growth_caps :
    4 + 7 = 11 ∧ 3 + 8 = 11 ∧ 2 + 9 = 11 ∧ 1 + 10 = 11 := by decide

theorem quadratic_product_caps :
    (2 + 9 = 11) ∧ (3 + (2 + 6) = 11) := by decide

theorem pure_commutator_moments (k : Nat) (hk : k ≤ 2) :
    (7 + 2) + k ≤ 11 := by omega

theorem first_three_primitives (k : Nat) (hk : k ≤ 2) :
    (k + 1) + 7 ≤ 11 := by omega

theorem next_primitive_caps :
    (2 + 1 ≤ 3) ∧ (3 + 1 = 4) ∧ (4 + 7 = 11) := by decide

end RKResearch.ERK12.ThreeLabelMixed
