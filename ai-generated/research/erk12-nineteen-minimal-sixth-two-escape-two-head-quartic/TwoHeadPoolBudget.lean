module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TwoHeadPoolBudget

theorem singletonPool (labels pairs : Nat) (l : 7 ≤ labels) (p : pairs ≤ 4) :
    3 ≤ labels-pairs := by omega

theorem exactActiveCounts (active pairs : Nat) (h : 4 ≤ active)
    (p : pairs ≤ 4) (r : active-4 = 8+pairs) :
    active = 12+pairs ∧ active-pairs = 12 ∧ 19-active = 7-pairs := by omega

theorem trueGrades :
    3+4 = 7 ∧ 4+7 = 11 ∧ 7+0 = 7 ∧ 5+6 = 11 := by decide

end RKCert.Research.ERK12.TwoHeadPoolBudget
