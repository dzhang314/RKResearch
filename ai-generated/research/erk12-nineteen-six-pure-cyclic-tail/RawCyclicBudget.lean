module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RawCyclicBudget

/-- The paid grade stays six after any number of raw coordinate quotients. -/
def topBudget (p m grade : Nat) : Nat := p - 1 - m - grade

theorem originalTopBudget : topBudget 12 0 6 = 5 := by decide

/-- A strict successor cannot use the first possible input position again. -/
theorem currentSuffixSuccessor (s i j : Nat)
    (hi : s - topBudget 12 0 6 ≤ i) (hij : i < j) :
    s - 4 ≤ j := by
  simp [topBudget] at *
  omega

/-- Raw quotient kernel is within the original pure bank: the exact
annihilator rank is preserved, not paid from a new width threshold. -/
theorem sameCodimensionAfterRawFold (s e k : Nat)
    (hRank : s = e + 5) (hk : k ≤ e) :
    s - k = (e - k) + 5 := by
  omega

theorem reimbursedEffectiveReveals (r d early core : Nat)
    (hr : r ≤ 6)
    (hEarly : early + d = 13) (hCore : core + d ≤ 6 - r) :
    early - core - 1 ≥ 6 + r := by
  omega

/-- Inside the true paid cyclic flag, the initial Newton shifts expose
precisely one extra successor after the independent consecutive markers. -/
theorem newtonSupportBudget (j : Nat) (hj : j ≤ 4) :
    (5 - j) - (4 - j) = 1 ∧ 6 + j + 1 ≤ 11 := by
  omega

/-- At the zero-pivot test the clearing polynomial has one more
different root than its allowed degree. -/
theorem pivotDegreeBudget (k predDegree markedDegree : Nat)
    (hk : 1 ≤ k) (hPred : predDegree ≤ k - 1)
    (hMarked : markedDegree ≤ predDegree + 1) :
    markedDegree < k + 1 := by
  omega

end RKCert.Research.ERK12.RawCyclicBudget
