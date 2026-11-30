module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.PositiveFoldBudget

theorem earlierRepresentative {donor receiver representative : Nat}
    (copiedAfter : representative ≤ donor)
    (strictTap : donor < receiver) :
    representative < receiver :=
  Nat.lt_of_le_of_lt copiedAfter strictTap

theorem pairMomentFold (a b x y : Int) (hcopy : y = x) :
    a * x + b * y = (a + b) * x := by
  subst y
  exact (Int.add_mul a b x).symm

theorem balancedPairStillCopies (a b x : Int) (hzero : a + b = 0) :
    a * x + b * x = 0 := by
  rw [← Int.add_mul, hzero, Int.zero_mul]

theorem positiveMarkCopiesAtUnit (a b : Int) (d : Nat) (h : 0 < d) :
    a * (0 : Int)^d = b * (0 : Int)^d := by
  cases d with
  | zero => omega
  | succ n => simp [Int.pow_succ]

theorem originalShiftBudget (m d : Nat)
    (hm : 1 ≤ m ∧ m ≤ 2) (hd : 1 ≤ d ∧ d ≤ 3) :
    m + d ≤ 5 ∧ m + d - 1 - m = d - 1 := by omega

theorem fourRemain (labels m : Nat)
    (hl : 6 ≤ labels) (hm : m ≤ 2) :
    4 ≤ labels - m := by omega

end RKCert.Research.ERK12.PositiveFoldBudget
