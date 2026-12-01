module

public import Init

@[expose] public section

namespace RKResearch.ERK12.MinimumEigenlineWeightedInsertion

theorem trueSeedAndInsertionCap (d k : Nat)
    (hd : d ≤ 3) (hk : k + 1 ≤ d) :
    d + 2 ≤ 5 ∧ 2 ≤ d + 2 ∧ (2 + k) + 1 ≤ d + 2 := by omega

theorem clockMarkCap (d k : Nat) (hk : k + 1 ≤ d) :
    (k + 1) + 1 ≤ d + 1 := by omega

theorem firstWeightedResidualGrade :
    1 + 1 = 2 ∧ 2 + 1 ≤ 11 := by decide

theorem comparisonCostRanks (d : Nat) (hd : d ≤ 3) :
    (d + 2) - 1 = d + 1 ∧ d + 1 ≤ 4 := by omega

theorem fourLabelsFromRank (labels : Nat) (h : 4 ≤ labels) :
    ¬ labels ≤ 3 := by omega

end RKResearch.ERK12.MinimumEigenlineWeightedInsertion
