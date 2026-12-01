module

public import Init

@[expose] public section

namespace RKResearch.ERK12.GeneralRadauCapture

theorem refundable_cut (r i m : Nat) (hr0 : 2 ≤ r) (hr1 : r ≤ 4)
    (hi : i + m = 13) (hm : m ≤ 5-r) :
    (i-1)-((5-r)-m)-1 = 6+r := by omega

theorem actual_marker_after_fourth (r i m : Nat) (hr : 2 ≤ r)
    (hi : i+m=13) (hm : m < 5-r) :
    11 ≤ i ∧ 14-4 < i := by omega

theorem actual_before_cut (i : Nat) (hi : 11 ≤ i) :
    (i - 1) < i ∧ (i - 2) < i := by omega

theorem grade_checks :
    5+6=11 ∧ 6+2≤11 ∧ 6+5=11 ∧ 3+3=6 := by decide

theorem dense_rank_refund (m : Nat) (hm : m ≤ 5) (hDense : 5 ≤ 5-m) :
    m=0 := by omega

theorem protected_numerators_incompatible (t u : Int)
    (_ht : t ≠ 0) (_hu : u ≠ 0) :
    ¬ (4*u-t=0 ∧ 5*u-t=0) ∧ ¬(4*t-u=0 ∧ 5*t-u=0) := by omega

end RKResearch.ERK12.GeneralRadauCapture
