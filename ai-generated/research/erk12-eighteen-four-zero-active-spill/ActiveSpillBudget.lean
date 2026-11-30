module

public import Init

@[expose] public section

namespace RKResearch.ERK12ActiveSpill

theorem livingPrefix (prefixLive rawTail : Nat) (hr : rawTail ≤ 5)
    (h : prefixLive + (6 - rawTail) = 14) : prefixLive = 8 + rawTail := by omega

theorem genuineReveals (g r anchor rawExtra : Nat)
    (hr : r = 2 ∨ r = 3) (ha : anchor ≤ 1)
    (hc : r = 3 → anchor = 0) (hx : g = 0 → r + anchor ≤ 2 + rawExtra) :
    6 + r ≤ (8 + g - anchor) + rawExtra := by omega

theorem highHead (labels regular removed earlier : Nat)
    (hl : 11 ≤ labels) (hr : regular + 1 = labels)
    (hp : removed ≤ 1) (he : earlier + removed + 5 ≥ regular) :
    4 ≤ earlier := by omega

theorem smallPairs (regular slots : Nat) (hr : regular = 6)
    (hslots : slots ≤ 12) (h : 2 * regular ≤ slots) : slots = 12 := by omega

theorem allModelNodes (openings headOnly effective : Nat) (h : openings ≤ 4)
    (ht : headOnly ≤ 2) (hp : effective ≤ openings + headOnly) :
    effective ≤ 6 := by omega

end RKResearch.ERK12ActiveSpill

#print axioms RKResearch.ERK12ActiveSpill.livingPrefix
#print axioms RKResearch.ERK12ActiveSpill.genuineReveals
#print axioms RKResearch.ERK12ActiveSpill.highHead
#print axioms RKResearch.ERK12ActiveSpill.smallPairs
#print axioms RKResearch.ERK12ActiveSpill.allModelNodes
