module

public import Init

@[expose] public section

namespace RKResearch.ERK12HighZeroSpill

theorem fourPools (raw livePairs rawPools : Nat)
    (hslots : raw+2*livePairs ≤ 5) (hr : rawPools ≤ raw)
    (hr₃ : rawPools ≤ 3) : livePairs+rawPools ≤ 4 := by omega

theorem stableVisibleBound (z k l eps : Nat)
    (hz : 6 ≤ z) (hk : k ≤ 4) (hl : l+1 ≤ k)
    (he : eps ≤ 1) (h : z = k+l+eps) :
    z ≤ 8 ∧ 3 ≤ k ∧ (k = 3 → z = 6 ∧ l = 2 ∧ eps = 1) := by omega

theorem residualNoSpill (z k k' l eps : Nat)
    (hk : k ≤ 4) (hl : l = 3) (hc : l+1 ≤ k)
    (h' : k' = k+1) (he : eps = 0)
    (hz : z = k'+l+eps) :
    z = 8 ∧ k = 4 ∧ k' = 5 := by omega

theorem enoughLivingBeforeCut (z lives early late : Nat)
    (hz : z ≤ 8) (hl : lives+z = 18)
    (hd : lives = early+late) (ht : late ≤ 6) :
    4 ≤ early := by omega

theorem missingConstantKillsHead (r model marks : Nat)
    (hmodel : model ≤ 4) (hseen : 6+r ≤ model+marks) :
    r+1 ≤ marks := by omega

#print axioms fourPools
#print axioms stableVisibleBound
#print axioms residualNoSpill
#print axioms enoughLivingBeforeCut
#print axioms missingConstantKillsHead

end RKResearch.ERK12HighZeroSpill
