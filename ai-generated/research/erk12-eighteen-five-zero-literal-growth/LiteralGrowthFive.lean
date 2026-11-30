module

public import Init

@[expose] public section

namespace RKResearch.ERK12LiteralGrowthFive

theorem growingHeadCensus (k r n : Nat)
    (hlo : r+2 ≤ n) (hhi : n+k ≤ r+5) (hk : 2 ≤ k) :
    k ≤ 3 ∧ n ≤ r+3 := by omega

theorem completionsNeeded (r marks openings events : Nat)
    (hm : marks+2 ≤ r)
    (ho : openings = 5) (he : 6+r ≤ events) :
    3 ≤ events-openings-marks := by omega

theorem firstCompletionDegree (r marks s : Nat)
    (hr : 2 ≤ r) (hr₅ : r ≤ 5)
    (hm : marks+2 ≤ r) (hs : s+1+marks = r) :
    s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega

theorem fiveFreeNumerator (roots inputDegree outputDegree : Nat)
    (hp : 8 ≤ roots) (hi : inputDegree ≤ 4)
    (ho : outputDegree ≤ 5) :
    inputDegree < roots ∧ outputDegree < roots := by omega

theorem residualGrowth (k rank : Nat)
    (hk : k ≤ 3) (hr : k+rank = 5) (hl : rank ≤ 2) :
    k = 3 ∧ rank = 2 := by omega

#print axioms growingHeadCensus
#print axioms completionsNeeded
#print axioms firstCompletionDegree
#print axioms fiveFreeNumerator
#print axioms residualGrowth

end RKResearch.ERK12LiteralGrowthFive
