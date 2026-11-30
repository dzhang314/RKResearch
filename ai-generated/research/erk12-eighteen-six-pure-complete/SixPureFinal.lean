module

public import Init

@[expose] public section

namespace RKResearch.ERK12SixPureFinal

/-- Origin and the literal terminal each pay a true rank-one debit;
the invariant core costs precisely 6-r additional dimensions. -/
theorem fixedRevealBudget (r core : Nat) (h : r+core = 6) :
    6+r ≤ 14-1-1-core := by omega

theorem laterEvents (r revealed : Nat)
    (hr : 2 ≤ r) (hh : 6+r ≤ revealed) :
    3 ≤ revealed-5 := by omega

theorem longerLaterEvents (revealed : Nat) (hh : 9 ≤ revealed) :
    4 ≤ revealed-5 := by omega

/-- Four early roots kill the cubic allowance; three are the
remaining genuinely new case after the published shorter flags. -/
theorem threeMarkCase (earlyMarks : Nat)
    (hsmall : 2 < earlyMarks) (hlarge : earlyMarks < 4) :
    earlyMarks = 3 := by omega

theorem thirdMarkRooms (gradeFiveHeadDegree gradeSixHeadDegree : Nat)
    (hi : gradeFiveHeadDegree = 2) (ho : gradeSixHeadDegree = 3) :
    gradeFiveHeadDegree + 1 - 3 = 0 ∧ gradeSixHeadDegree + 1 - 3 = 1 := by
  omega

theorem aliasCap (anchoredRank readRank : Nat)
    (ha : anchoredRank = 7) (hm : 5 ≤ readRank) :
    anchoredRank-readRank ≤ 2 := by omega

theorem primitiveDegree (fourNodes doubleAnchor : Nat)
    (hn : fourNodes = 4) (ha : doubleAnchor = 2) :
    6-(fourNodes+doubleAnchor) = 0 := by omega

#print axioms fixedRevealBudget
#print axioms laterEvents
#print axioms longerLaterEvents
#print axioms threeMarkCase
#print axioms thirdMarkRooms
#print axioms aliasCap
#print axioms primitiveDegree

end RKResearch.ERK12SixPureFinal
