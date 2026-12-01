module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AllOmittedRefundCosts

theorem lost_evaluation_rank
    (old fresh q distinct : Nat)
    (ho : old=5) (hlower : 4≤fresh)
    (h : fresh+q≤old+distinct) (hloss : distinct<q) :
    fresh=4 := by omega

theorem exact_two_omissions
    (q distinct : Nat) (hq : q=2) (hd : distinct≤q)
    (hl : q≤distinct) : distinct=2 := by omega

theorem old_payments :
    2+9=11 ∧ 1+10=11 ∧ 5-2+1=4 := by decide

end RKResearch.ERK12.AllOmittedRefundCosts
