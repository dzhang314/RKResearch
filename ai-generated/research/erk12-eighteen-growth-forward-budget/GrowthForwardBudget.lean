module

public import Init

@[expose] public section

namespace RKResearch.ERK12GrowthForwardBudget

theorem livingInvariantHeadCount (k z r n : Nat)
    (hk : k ≤ 5) (hz : z ≤ 2*k+2) (hn : n+k ≤ r+z) :
    n < 8+r := by omega

theorem notOnlyHeadMarks (r core reveals : Nat)
    (hr : 2 ≤ r) (hc : core+r = 5) (hv : 6+r ≤ reveals) :
    core+1 < reveals := by omega

theorem missingConstantForcesRoots (r observed headMarks : Nat)
    (ho : observed ≤ 4) (h : 6+r ≤ observed+headMarks) :
    r+1 ≤ headMarks := by omega

theorem largeLengthForeignBound (r core marks : Nat)
    (hr : 4 ≤ r) (hc : core+r = 5) (hm : marks ≤ core+1) :
    marks ≤ r-2 := by omega

theorem rankThreeLiteralFails (z n : Nat)
    (hz : z ≤ 7) (hn : n+3 ≤ 2+z) :
    n < 7 := by omega

#print axioms livingInvariantHeadCount
#print axioms notOnlyHeadMarks
#print axioms missingConstantForcesRoots
#print axioms largeLengthForeignBound
#print axioms rankThreeLiteralFails

end RKResearch.ERK12GrowthForwardBudget
