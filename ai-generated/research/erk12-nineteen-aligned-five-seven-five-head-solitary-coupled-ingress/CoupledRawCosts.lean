module
public import Init

@[expose] public section

namespace ERK12.FiveHeadCoupledIngress

theorem anchoredRawCap (raw r epsilon : Nat)
    (hr : r ≤ 1) (he : epsilon ≤ 1)
    (h : raw = r + 2 + epsilon) : raw ≤ 4 := by
  omega

theorem mixedDegrees (r l s q h : Nat)
    (hr : r ≤ 1) (hl : l ≤ 1)
    (hs : s ≤ 4) (hq : q ≤ 4) (hh : h ≤ 4) :
    r + h ≤ 5 ∧ l + s ≤ 5 ∧ 6 + r + l ≤ 8 ∧ q + h ≤ 8 := by
  omega

theorem mixedGrade : 2 + 3 + 6 = 11 := by
  decide

end ERK12.FiveHeadCoupledIngress
