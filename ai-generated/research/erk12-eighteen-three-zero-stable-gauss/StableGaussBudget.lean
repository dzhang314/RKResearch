module

public import Init

@[expose] public section

namespace RKResearch.ERK12StableGauss

theorem oneRawRead (q g : Nat) (hg : g = 3) (hraw : g ≤ q + 1)
    (hanchor : q ≤ 2) : q = 2 := by omega

theorem orbitSupport (raw core active : Nat) (hr : raw ≤ 1)
    (hc : core ≤ 2) (hu : active ≤ raw + core) (ha : 5 ≤ active) :
    False := by omega

theorem rankThreeLabelDebit (off : Nat) (hl : 4 ≤ off)
    (h : off ≤ 8 → 1 + off ≤ 2) : 9 ≤ off := by omega

theorem exceptionalFactorBudget (f q r : Nat)
    (hf : f ≤ 3) (hq : q ≤ 4) (hr : r ≤ 1) :
    6 + r ≤ 7 ∧ f + q ≤ 7 ∧ f + r ≤ 4 ∧ f + r + 1 ≤ 5 := by omega

end RKResearch.ERK12StableGauss

#print axioms RKResearch.ERK12StableGauss.oneRawRead
#print axioms RKResearch.ERK12StableGauss.orbitSupport
#print axioms RKResearch.ERK12StableGauss.rankThreeLabelDebit
#print axioms RKResearch.ERK12StableGauss.exceptionalFactorBudget
