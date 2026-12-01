module

public import Init

@[expose] public section

namespace RKResearch.ERK12.CoupledRankCosts

theorem one_raw_kernel_and_rank (r : Nat) (hr : r≤4) :
    5-r=1 → r=4 := by omega

theorem anchored_raw_need (r eps : Nat) (hn : 2≤r-1-eps) :
    3+eps≤r := by omega

theorem three_old_raws_exceed_refund
    (pure old : Nat) (hp : 3≤pure) (ho : old≤1) : 2≤pure-old := by omega

theorem actual_grades : 5+6=11 ∧ 4+7=11 ∧ 2+9=11 := by decide

end RKResearch.ERK12.CoupledRankCosts
