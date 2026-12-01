module
public import Init

@[expose] public section

namespace ERK12.FiveHeadCoupledQuarticCut

theorem physicalCut (i heads : Nat) (h : i = heads + 4)
    (lower : 4 ≤ heads) (upper : heads ≤ 9) : 8 ≤ i ∧ i ≤ 13 := by
  omega

theorem headPrimitiveCap (m : Nat) (hm : m ≤ 5) : 4 + m ≤ 9 := by
  omega

theorem highestMixedCost : 3 + 3 + 5 = 11 ∧ 4 + 2 + 7 = 13 := by
  decide

end ERK12.FiveHeadCoupledQuarticCut
