module

public import Init

@[expose] public section

namespace RKResearch.ERK12.OmittedUnitRefundCosts

theorem chronological_edit (i p j : Nat) (hi : i ≤ p) (hj : p < j) :
    i < j := by omega

theorem original_and_top_defects :
    2+9=11 ∧ 1+10=11 := by decide

theorem aligned_rank_refund (fresh old q : Nat)
    (hold : old=5) (hq : 1≤q) (hlower : 4≤fresh) (hsubset : fresh+q≤old) :
    fresh=4 ∧ q=1 := by omega

end RKResearch.ERK12.OmittedUnitRefundCosts
