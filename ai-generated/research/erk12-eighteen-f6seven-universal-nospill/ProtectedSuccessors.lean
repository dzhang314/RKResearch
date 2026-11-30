module

public import Init

@[expose] public section

namespace RKResearch.ERK12ProtectedSuccessors

/-- With three raw successor slots the two remaining slots
are the distinct original last two living clocks, hence
the pair count is zero rather than one. -/
theorem protectedThreePools (raw rawPools livePairs : Nat)
    (ht : raw+2 ≤ 5) (hslots : raw+2*livePairs ≤ 5)
    (hr : rawPools ≤ raw) (h3 : raw = 3 → livePairs = 0) :
    rawPools+livePairs ≤ 3 := by omega

theorem allRawCensus (z g eps : Nat)
    (hg : g = 6) (hε : eps ≤ 1) (hz : z = g+eps+4) :
    (z = 10 ∧ eps = 0) ∨ (z = 11 ∧ eps = 1) := by omega

theorem atMostOneLivingRepeat (lives features : Nat)
    (hl : lives = 8) (hf : 7 ≤ features) (hf' : features ≤ lives) :
    lives-features ≤ 1 := by omega

#print axioms protectedThreePools
#print axioms allRawCensus
#print axioms atMostOneLivingRepeat

end RKResearch.ERK12ProtectedSuccessors
