module
public import Init

@[expose] public section

namespace ERK12.FiveHeadConstantCoupling

theorem copiedCorrectionCost (a : Nat) (h : a ≤ 1) :
    1 + a ≤ 3 ∧ 1 + a + 1 ≤ 5 := by
  omega

theorem quarticPhysicalCount (raw head honest : Nat)
    (hr : raw = 2) (hh : 14 ≤ head) (ho : 3 ≤ honest)
    (sum : raw + head + honest = 19) :
    head = 14 ∧ honest = 3 := by
  omega

theorem anchoredRoom (codim : Nat) (h : codim ≤ 1) :
    2 ≤ 3 - codim := by
  omega

end ERK12.FiveHeadConstantCoupling
