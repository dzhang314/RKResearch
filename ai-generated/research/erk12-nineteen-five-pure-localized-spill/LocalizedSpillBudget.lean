module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedSpillBudget

theorem noLateRankBeforeMarker (r m d : Nat) (hr : r ≤ 5)
    (hCore : d ≤ 5 - r) (hLate : m ≤ d + 1) :
    m ≤ 6 - r := by omega

theorem reimbursedRevealRank (r m p d core : Nat) (hr : r ≤ 5)
    (hRepresentatives : p + m + 1 = 17) (hLate : m ≤ d + 2)
    (hCore : core + d ≤ 5 - r) : 8 + r ≤ p - core - 1 := by omega

theorem threePaidShiftDegrees (j : Nat) (hj : j ≤ 3) :
    j ≤ 4 ∧ j + 1 ≤ 5 ∧ j + 2 ≤ 6 := by omega

theorem incompatibleSuccessorRatios (t x : Int)
    (h₁ : 4 * t = 3 * x) (h₂ : 5 * t = 4 * x) : x = 0 := by omega

end RKCert.Research.ERK12.LocalizedSpillBudget
