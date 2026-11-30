module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.StationaryComplete

theorem terminalUnit (b y ell : Int) (hb : b ≠ 0)
    (identity : ell = -b*y) (support : y ≠ 0 → ell = 0) : y=0 := by
  by_cases hy : y=0
  · exact hy
  · have h : (-b)*y=0 := identity.symm.trans (support hy)
    rcases Int.mul_eq_zero.mp h with hz | hz
    · exact False.elim (hb (by omega))
    · exact hz

theorem highRootFactor (grade remaining : Nat) (high : 9 < grade)
    (cap : grade+remaining=11) :
    (grade=10 ∧ remaining=1) ∨ (grade=11 ∧ remaining=0) := by omega

theorem nontrivialPartitionParts (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (codim : a+b=2) : a=1 ∧ b=1 := by omega

theorem comparisonWidths : 19-2=17 ∧ 19-1=18 := by decide

end RKCert.Research.ERK12.StationaryComplete
