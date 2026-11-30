module

public import Init

@[expose] public section

namespace RKResearch.ERK12FullLiteralFinal

theorem lowQuarticProducts (marks support : Nat)
    (hm : 7 ≤ marks) (hs : support ≤ 3) :
    support < marks-2 := by omega

theorem paidForeignProduct (degree : Nat) (hd : degree ≤ 4) :
    2+degree+degree ≤ 11 := by omega

theorem rawResidualRank (z core marked : Nat)
    (hz : z ≤ 11) (hc : core = 3) (hm : 7 ≤ marked) :
    z-core-marked ≤ 1 := by omega

theorem noMoreThanFiveScores (preOrigin finalOrigin scored : Nat)
    (hpre : preOrigin ≤ 4) (hfinal : finalOrigin ≤ 1)
    (hs : scored ≤ preOrigin+finalOrigin) :
    2*scored ≤ 10 := by omega

theorem remainingCounts (z eps rank : Nat)
    (hz : z ≤ 10) (he : eps ≤ 1) (hr : 4 ≤ rank)
    (hq : z = 5+eps+rank) (hh : rank ≤ 4) :
    (z = 9 ∧ eps = 0) ∨ (z = 10 ∧ eps = 1) := by omega

theorem gaussPeerCount (living away atOne : Nat)
    (hl : living = 8) (ha : 6 ≤ away) (ht : 2 ≤ atOne)
    (hc : living = away+atOne) : away = 6 ∧ atOne = 2 := by omega

#print axioms lowQuarticProducts
#print axioms paidForeignProduct
#print axioms rawResidualRank
#print axioms noMoreThanFiveScores
#print axioms remainingCounts
#print axioms gaussPeerCount

end RKResearch.ERK12FullLiteralFinal
