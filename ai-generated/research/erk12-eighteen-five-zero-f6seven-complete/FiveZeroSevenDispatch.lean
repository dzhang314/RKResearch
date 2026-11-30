module

public import Init

@[expose] public section

namespace RKResearch.ERK12FiveZeroSevenDispatch

theorem rawRankBound (raw annihilator anchoredPure : Nat)
    (hr : raw ≤ 8) (ha : 4 ≤ annihilator)
    (hh : anchoredPure + annihilator ≤ raw) :
    anchoredPure ≤ 4 := by omega

theorem pureGainContradiction (low high required : Nat)
    (hl : low = 5) (hh : high = 7) (hr : 3 ≤ required)
    (hg : required ≤ high-low) : False := by omega

theorem sixOnly (f : Nat) (hl : 6 ≤ f) (hh : f ≤ 7) (he : f ≠ 7) :
    f = 6 := by omega

#print axioms rawRankBound
#print axioms pureGainContradiction
#print axioms sixOnly

end RKResearch.ERK12FiveZeroSevenDispatch
