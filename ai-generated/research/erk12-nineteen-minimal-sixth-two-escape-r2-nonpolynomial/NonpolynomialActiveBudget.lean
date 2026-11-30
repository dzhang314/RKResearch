module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.NonpolynomialActiveBudget

theorem eightBalanced (n m : Nat) (cap : n ≤ 16) (pairs : n = 2*m)
    (live : 8 ≤ m) : m=8 ∧ n=16 := by omega

theorem oneExtra (n m : Nat) (count : n=15) (active : m ≤ n)
    (repeatCap : n-m ≤ 2) (notDistinct : m < n) :
    13 ≤ m ∧ m ≤ 14 := by omega

theorem lateReveals (earlier : Nat) (h : 11 ≤ earlier) :
    8 ≤ earlier-1 ∧ 10 ≤ earlier-1 := by omega

theorem actualPairing :
    1+4+6=11 ∧ 4+7=11 ∧ 6+5=11 ∧ 6+2=8 := by decide

end RKCert.Research.ERK12.NonpolynomialActiveBudget
