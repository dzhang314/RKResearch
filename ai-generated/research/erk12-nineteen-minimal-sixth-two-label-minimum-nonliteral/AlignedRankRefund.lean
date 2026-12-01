module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedRankRefund

theorem top_nonunary_factor (factor others : Nat)
    (ht : factor+others≤11) (ho : 1≤others) :
    factor≤10 := by omega

theorem counts_and_original_payments :
    1+10=11 ∧ 2+9=11 ∧ 19-2=17 ∧ 5-1=4 := by decide

theorem direct_sum_refund (old fresh : Nat)
    (hold : old=5) (hsum : fresh+1=old) : fresh=4 := by omega

end RKResearch.ERK12.AlignedRankRefund
