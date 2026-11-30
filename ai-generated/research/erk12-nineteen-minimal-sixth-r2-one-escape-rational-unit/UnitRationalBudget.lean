module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.UnitRationalBudget

theorem atLeastEightEarlierNonzero (earlier later skipped : Nat)
    (hactive : earlier + later = 12) (hlater : later ≤ 3)
    (hskip : skipped ≤ 1) :
    earlier - skipped ≥ 6 + 2 := by omega

theorem fiveLabelAnnihilatorFits (active other : Nat)
    (ha : active ≤ 4) (ho : other ≤ 1) :
    active + other ≤ 5 := by omega

theorem allSuccessorsActive (active quiet : Nat)
    (h : active + quiet ≤ 3) (hl : active ≥ 3) :
    active = 3 ∧ quiet = 0 := by omega

theorem twoMarkSubtraction (a b y z : Int)
    (h : a + b = 0) (hm : y*a + z*b = 0) :
    (z-y)*b = 0 := by
  have hh : y*(a+b)=0 := by rw [h, Int.mul_zero]
  rw [Int.mul_add] at hh
  rw [Int.sub_mul]
  omega

theorem degreeTwoDifference (n : Nat) (h : n ≤ 2) : n < 3 := by omega

end RKCert.Research.ERK12.UnitRationalBudget
