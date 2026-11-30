module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.CyclicR4Taps

theorem fifthClearedFactor (t s x : Int) :
    let D := 3*t - 2*s
    ((2*s - t)*D + 3*(s - t)*(x - t)) * (3*t*s + (t - 2*s)*x) -
      (3*t*(x - t) + D*(t + s)) * (3*x^2 - 4*(t + s)*x + 6*t*s) =
        -9*t*(x - t)*(x - s)^2 := by
  dsimp
  grind

theorem trueFifthTapBudget :
    3 + 1 + 1 = 5 ∧ 1 + 4 + 6 = 11 := by decide

theorem fittedFactorDegreeBudget (a q N : Nat) (ha : a ≤ 3)
    (hq : q ≤ 4) (hN : 9 ≤ N) : a + q < N := by omega

end RKCert.Research.ERK12.CyclicR4Taps
