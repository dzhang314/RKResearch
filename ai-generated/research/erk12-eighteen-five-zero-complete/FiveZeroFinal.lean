module

public import Init

@[expose] public section

namespace RKResearch.ERK12FiveZeroFinal

theorem stableRawOrigin (q rawRank : Nat)
    (hq1 : 3 ≤ q) (hq2 : q ≤ 3) (hr : q+rawRank = 5) :
    q = 3 ∧ rawRank = 2 := by omega

theorem invariantTwoRoomPrefix (models rawForeign liveForeign anch : Nat)
    (hm : models ≤ 5) (hr : rawForeign ≤ 2)
    (hl : liveForeign ≤ 1) (ha : anch ≤ 1) :
    models+rawForeign+liveForeign+anch < 10 := by omega

theorem unmatchedExteriors (masks lives raw : Nat)
    (hm : masks = 4) (hl : lives = 11) (hr : raw = 3) :
    lives+raw = 18-masks := by omega

theorem zeroPeerDebit (unmatched origin zeroOther : Nat)
    (hu : unmatched = 3) (ho : origin = 1) (hz : zeroOther = 1) :
    unmatched-origin-zeroOther = 1 := by omega

theorem rawRankInterval (k r : Nat)
    (hr : 2 ≤ r) (hk : 5 ≤ 2*k+1) (hu : k+r ≤ 5) :
    2 ≤ k ∧ k ≤ 3 := by omega

#print axioms stableRawOrigin
#print axioms invariantTwoRoomPrefix
#print axioms unmatchedExteriors
#print axioms zeroPeerDebit
#print axioms rawRankInterval

end RKResearch.ERK12FiveZeroFinal
