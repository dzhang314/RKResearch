module

public import Init

@[expose] public section

namespace RKResearch.ERK12SilentFour

theorem shortSupport (live active labels : Nat)
    (hl : live = 14) (ht : active + 1 ≤ live) (hd : 2 * labels ≤ active) :
    labels ≤ 6 := by omega

theorem sixPairsSaturate (live active : Nat)
    (hl : live = 14) (ht : active + 2 ≤ live) (hd : 2 * 6 ≤ active) :
    active = 12 := by omega

theorem lateTwoPairDebit (after lost early : Nat)
    (ha : after ≤ 5) (hl : 2 * lost ≤ after) (h : early + lost = 6) :
    4 ≤ early := by omega

theorem physicalOpeningRoom (raw live physical r : Nat)
    (hp : physical = 12) (h : raw + live + 1 = physical)
    (hr : raw + r ≤ 5) :
    6 + r ≤ live := by omega

theorem anchorsForceFive (openings extra effective : Nat)
    (ho : openings ≤ 4) (he : extra ≤ 1) (h : effective ≤ openings + extra) :
    effective ≤ 5 := by omega

theorem firstTwoCuts (u : Int) :
    5 - 3 - u = 2 - u ∧ 5 - 4 - u = 1 - u ∧ 6 - 4 - u = 2 - u := by omega

end RKResearch.ERK12SilentFour

#print axioms RKResearch.ERK12SilentFour.shortSupport
#print axioms RKResearch.ERK12SilentFour.sixPairsSaturate
#print axioms RKResearch.ERK12SilentFour.lateTwoPairDebit
#print axioms RKResearch.ERK12SilentFour.physicalOpeningRoom
#print axioms RKResearch.ERK12SilentFour.anchorsForceFive
#print axioms RKResearch.ERK12SilentFour.firstTwoCuts
