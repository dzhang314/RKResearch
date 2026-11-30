module

public import Init

@[expose] public section

namespace RKResearch.ERK12StableHighZeros

theorem stableRawRank (z k eps r : Nat)
    (hz : 6 ≤ z) (hr : 2 ≤ r) (hu : k+r ≤ 5)
    (he : eps ≤ 1) (hq : z ≤ 2*k+eps) :
    k = 3 ∧ r = 2 ∧ z ≤ 7 ∧ (z = 7 → eps = 1) := by omega

theorem saturatedHeads (z lives head : Nat)
    (hwidth : lives+z = 18) (hz : 6 ≤ z) (hh : 5 ≤ head)
    (hcount : 7+head ≤ lives) :
    z = 6 ∧ lives = 12 ∧ head = 5 := by omega

theorem noThirdOriginPeer (lives head extra : Nat)
    (hl : lives = 12) (hh : 5 ≤ head) (he : 1 ≤ extra)
    (hcount : 7+head+extra ≤ lives) : False := by omega

theorem originDoesNotGiveExtraMark (model marks : Nat)
    (hy : (model ≤ 4 ∧ marks ≤ 3) ∨
          (model ≤ 5 ∧ marks ≤ 2)) :
    model+marks < 8 := by omega

#print axioms stableRawRank
#print axioms saturatedHeads
#print axioms noThirdOriginPeer
#print axioms originDoesNotGiveExtraMark

end RKResearch.ERK12StableHighZeros
