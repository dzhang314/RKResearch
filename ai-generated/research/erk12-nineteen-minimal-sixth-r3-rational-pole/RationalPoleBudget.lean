module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RationalRankTwoPole

theorem extendZeroMoments (eta : Int) (h k : Nat → Int) (n : Nat)
    (h0 : h 0 = 0) (step : ∀ j, h (j+1) = eta * h j + k j)
    (known : ∀ j, j ≤ n → k j = 0) : ∀ j, j ≤ n+1 → h j = 0 := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have hl : j ≤ n := by omega
    have hm : j ≤ n+1 := by omega
    rw [step j, ih hm, known j hl, Int.mul_zero, Int.zero_add]

theorem primitiveAndProductBudgets :
    1+4+6=11 ∧ 3+4+4=11 ∧ 3+8=11 ∧ 5+4+2=11 ∧
    4+3+4=11 ∧ 3+7≤11 := by decide

theorem degreesAndPhysicalCount :
    10+1=11 ∧ 11+1=12 ∧ 12+1=13 ∧ 13+2=15 ∧
    8>3+4 ∧ 15+2+3>19 := by decide

end RKCert.Research.ERK12.RationalRankTwoPole
