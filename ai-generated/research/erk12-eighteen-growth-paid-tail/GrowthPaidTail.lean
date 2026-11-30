module

public import Init

@[expose] public section

namespace RKResearch.ERK12GrowthPaidTail

theorem lateRevealBudget (removed earlyRows earlyCore r : Nat)
    (hrows : earlyRows+removed = 12)
    (hcore : earlyCore+removed+r ≤ 5) :
    6+r ≤ earlyRows-earlyCore-1 := by omega

theorem singularRankFour (z rawMarks livingMarks : Nat)
    (hz : z ≤ 10) (hr : rawMarks < z) (hl : livingMarks ≤ 1) :
    rawMarks+livingMarks < 11 := by omega

theorem rawHeadNormalBudget (z marks : Nat)
    (hz : z ≤ 11) (hm : marks ≤ z) (he : 11 ≤ marks) :
    z = 11 ∧ marks = 11 := by omega

theorem markerAfterOrigin (live before : Nat)
    (hl : live = 7) (hb : 2 ≤ before) :
    live-before ≤ 5 := by omega

#print axioms lateRevealBudget
#print axioms singularRankFour
#print axioms rawHeadNormalBudget
#print axioms markerAfterOrigin

end RKResearch.ERK12GrowthPaidTail
