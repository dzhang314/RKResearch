module

public import Init

@[expose] public section

namespace RKResearch.ERK12TwoRawClockStability

/-- A genuine output at one living pool consumes a pair. At most
two independent raw clock labels can contribute the other pools. -/
theorem threePools (raw livePairs rawPools : Nat)
    (hslots : raw+2*livePairs ≤ 5) (hr : rawPools ≤ raw)
    (hr₂ : rawPools ≤ 2) : livePairs+rawPools ≤ 3 := by omega

theorem fiveRawClockCap (k l : Nat)
    (h₁ : l+1 ≤ k) (h₂ : l+k ≤ 5) : l ≤ 2 := by omega

theorem stableFiveCensus (k l e : Nat)
    (h₁ : l+1 ≤ k) (h₂ : l+e+k = 5) (he : e ≤ 1) :
    (k = 3 ∧ l = 1 ∧ e = 1) ∨
    (k = 3 ∧ l = 2 ∧ e = 0) ∨
    (k = 4 ∧ l = 0 ∧ e = 1) ∨
    (k = 4 ∧ l = 1 ∧ e = 0) ∨
    (k = 5 ∧ l = 0 ∧ e = 0) := by omega

theorem oneStepForcesSpread (k k' liveNow liveSpread : Nat)
    (hk : k' = k+1) (hnow : liveNow+k' = 7)
    (hspread : 6 ≤ liveSpread+k) (hle : liveSpread ≤ liveNow) :
    liveNow = liveSpread := by omega

theorem twoStepNoGrowth (k k' liveNow liveSpread : Nat)
    (hk : k' = k+2) (hnow : liveNow+k' = 7)
    (hspread : 6 ≤ liveSpread+k) (hle : liveSpread ≤ liveNow) :
    False := by omega

#print axioms threePools
#print axioms fiveRawClockCap
#print axioms stableFiveCensus
#print axioms oneStepForcesSpread
#print axioms twoStepNoGrowth

end RKResearch.ERK12TwoRawClockStability
