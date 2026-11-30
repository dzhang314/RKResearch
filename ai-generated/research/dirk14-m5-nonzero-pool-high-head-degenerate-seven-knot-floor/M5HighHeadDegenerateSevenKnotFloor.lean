module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateSevenKnotFloor

theorem distinctWeightedClockFloor (n early extra head : Nat)
    (small : 6≤n) (extras : n=6 → extra=2)
    (headCount : n=6 → head=5+extra)
    (earlyFloor : 5≤early) (seen : early≤head)
    (five : n=6 → extra=2 → early=5 → False)
    (six : n=6 → extra=2 → early=6 → False)
    (seven : n=6 → extra=2 → early=7 → False) :
    7≤n := by
  by_cases h : n=6
  · have e := extras h
    have hh := headCount h
    have c : early=5 ∨ early=6 ∨ early=7 := by omega
    rcases c with he | he | he
    · exact False.elim (five h e he)
    · exact False.elim (six h e he)
    · exact False.elim (seven h e he)
  · omega

end RKResearch.DIRK14.M5HighHeadDegenerateSevenKnotFloor

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenKnotFloor.distinctWeightedClockFloor
