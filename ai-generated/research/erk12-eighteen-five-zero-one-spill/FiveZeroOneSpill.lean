module

public import Init

@[expose] public section

namespace RKResearch.ERK12FiveZeroOneSpill

theorem enoughLivingLabels (r labels lost : Nat)
    (hr : 1 ≤ r) (h : 6 ≤ labels) (hl : lost+r ≤ 4) :
    r+2 ≤ labels-lost := by omega

theorem atLeastThreeResidualLabels (labels missing : Nat)
    (h : 6 ≤ labels) (hm : missing ≤ 3) :
    3 ≤ labels-missing := by omega

theorem delayedEarlyRank (k r removed lateMask earlyRows : Nat)
    (hk : k+r = 5) (hm : lateMask+removed ≤ k)
    (he : earlyRows+removed = 12) :
    6+r ≤ earlyRows-lateMask-1 := by omega

/-- Either an absent model detector loses a model event or a
raw head-only one consumes a foreign raw direction. -/
theorem missingModelDebit (r model foreign anch : Nat)
    (ha : anch ≤ 1)
    (h : (model ≤ 4 ∧ foreign ≤ r) ∨
         (model ≤ 5 ∧ foreign+1 ≤ r)) :
    ¬ 6+r ≤ model+foreign+anch := by omega

theorem twoLengthThirdEvent (openings events : Nat)
    (ho : openings = 5) (he : 8 ≤ events) :
    3 ≤ events-openings := by omega

theorem paidClockSpill (g : Nat) (hg : g = 6) : g+1 = 7 := by omega

#print axioms enoughLivingLabels
#print axioms atLeastThreeResidualLabels
#print axioms delayedEarlyRank
#print axioms missingModelDebit
#print axioms twoLengthThirdEvent
#print axioms paidClockSpill

end RKResearch.ERK12FiveZeroOneSpill
