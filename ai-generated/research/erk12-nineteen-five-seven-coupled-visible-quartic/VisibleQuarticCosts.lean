module

public import Init

@[expose] public section

namespace RKResearch.ERK12.VisibleQuarticCosts

theorem quartic_rank_drop (f r : Nat)
    (hf : 3≤f) (hl : f≤r+1) (hr : r≤2) :
    f=3 ∧ r=2 := by omega

theorem original_product_caps :
    5+6=11 ∧ 4+7=11 ∧ 5-4=1 ∧ 4-2=2 ∧ 3-1=2 := by decide

end RKResearch.ERK12.VisibleQuarticCosts
