module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateSixKnotJoin

theorem singleExtraCases (head before extra : Nat)
    (count : head=5+extra) (atMostOne : extra≤1)
    (floor : 6≤head) (cleanFloor : 5≤before) (headPrefix : before≤head) :
    head=6 ∧ (before=5 ∨ before=6) := by omega

theorem bothExtrasRequired (head before extraAtZero extraAtA : Nat)
    (zeroBit : extraAtZero≤1) (aBit : extraAtA≤1)
    (count : head=5+extraAtZero+extraAtA) (floor : 6≤head)
    (cleanFloor : 5≤before) (headPrefix : before≤head)
    (late : head=6 → before=5 → False)
    (all : head=6 → before=6 → False) :
    extraAtZero=1 ∧ extraAtA=1 := by
  by_cases h : extraAtZero+extraAtA≤1
  · have h6 : head=6 := by omega
    have hs : before=5 ∨ before=6 := by omega
    rcases hs with he | he
    · exact False.elim (late h6 he)
    · exact False.elim (all h6 he)
  · omega

end RKResearch.DIRK14.M5HighHeadDegenerateSixKnotJoin

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSixKnotJoin.bothExtrasRequired
