module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedMaximalPrimalManyHeads

theorem localRankToHeadCount (k q localRank head extras : Nat)
    (hk : k+q = 5) (hl : localRank+k = 19)
    (he : localRank = head+extras) (hcap : extras ≤ 7) :
    7+q ≤ head := by omega

theorem enoughHonestInterior (q livingHead honest : Nat)
    (hq : 2 ≤ q) (hl : livingHead+q ≤ 5)
    (hh : 5 ≤ honest+livingHead) :
    2 ≤ honest := by omega

theorem twoBadClocksExhaustAllowance (n bad zeros : Nat)
    (hn : 11 ≤ n) (hb : bad ≤ 2) (hz : n ≤ zeros+bad) :
    9 ≤ zeros := by omega

theorem survivingHeadCensus (q n bad zeros : Nat)
    (hq : 2 ≤ q) (hn : 7+q ≤ n) (hb : bad ≤ 2)
    (hz : n ≤ zeros+bad) (hsmall : zeros < 9) :
    (q = 3 ∧ n = 10 ∧ bad = 2) ∨
    (q = 2 ∧ ((n = 9 ∧ 1 ≤ bad) ∨ (n = 10 ∧ bad = 2))) := by omega

theorem trueLocalGradeCaps :
    2+2=4 ∧ 2+2+1=5 ∧ 2+2+1+1=6 ∧ 5+1=6 := by decide

end RKResearch.ERK12.AlignedMaximalPrimalManyHeads
