module

public import Init

@[expose] public section

namespace RKResearch.ERK12.FiveSevenNoninvariantEigenline

theorem supportBound (n e : Nat)
    (hlo : n ≤ e + 2) (hiso : 2 * e ≤ n) :
    n ≤ 4 := by omega

theorem fullSpreadPair (n e : Nat)
    (hlo : n ≤ e + 1) (hiso : 2 * e ≤ n) (hconst : 1 ≤ e) :
    n = 2 ∧ e = 1 := by omega

theorem shortSupportConstant (n e : Nat)
    (hn : n ≤ 3) (hiso : 2 * e ≤ n) (hconst : 1 ≤ e) :
    e = 1 := by omega

theorem exceptionalPhaseRanks (n e5 e6 : Nat)
    (hne : 2 ≤ e5) (hsp : e6 ≤ e5 + 1)
    (hh : e6 + 1 = n) (hi : 2 * e5 ≤ n) :
    n = 4 ∧ e5 = 2 ∧ e6 = 3 := by omega

theorem twoVaryingFactors (a b extra : Nat)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (htop : a + b + extra = 11) :
    (a = 5 ∧ b = 5 ∧ extra = 1) ∨
    (a = 5 ∧ b = 6 ∧ extra = 0) ∨
    (a = 6 ∧ b = 5 ∧ extra = 0) := by omega

theorem threeVaryingFactorsImpossible (a b c : Nat)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hc : 5 ≤ c) :
    11 < a + b + c := by omega

theorem advanceAndProductPayment :
    1 + 4 + 6 = 11 ∧ 1 + 5 + 5 = 11 ∧
    2 + 9 = 11 ∧ 1 + 10 = 11 ∧ 1 + 5 + 6 = 12 := by decide

end RKResearch.ERK12.FiveSevenNoninvariantEigenline
