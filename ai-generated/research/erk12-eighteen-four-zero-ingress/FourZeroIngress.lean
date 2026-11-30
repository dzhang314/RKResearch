module

public import Init

@[expose] public section

namespace RKResearch.ERK12FourZeroIngress

theorem onePureRank (q six : Nat) (hlo : 3 ≤ q) (hcap : q ≤ six + 1)
    (hg : six ≤ 2) : q = 3 ∧ six = 2 := by omega

theorem fourRawGrowth (living raw f : Nat) (h : f = 7)
    (hl : living = 3) (hr : living + raw = f) : raw = 4 := by omega

theorem headSaturation (r u m n : Nat) (hm : m + 2 = r + u)
    (hn : n + u ≤ m + 4) (hlo : r + 2 ≤ n) : n = r + 2 := by omega

theorem activeRawCount (k q raw : Nat)
    (hraw : 1 ≤ raw) (hbudget : raw + 1 ≤ k) (hs : k ≤ q)
    (hq : raw + q = 4) : (k = 2 ∨ k = 3) ∧ raw = 1 ∧ q = 3 := by omega

end RKResearch.ERK12FourZeroIngress

#print axioms RKResearch.ERK12FourZeroIngress.onePureRank
#print axioms RKResearch.ERK12FourZeroIngress.fourRawGrowth
#print axioms RKResearch.ERK12FourZeroIngress.headSaturation
#print axioms RKResearch.ERK12FourZeroIngress.activeRawCount
