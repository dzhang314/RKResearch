module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.SilentPoleAxes

theorem lastNumericalMoment (eta : Int) (sigma s : Nat → Int)
    (h0 : s 0 = 0) (rel : ∀ j, s (j+1) = eta * s j + sigma j)
    (hs : ∀ j, j ≤ 11 → sigma j = 0) : ∀ j, j ≤ 12 → s j = 0 := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have h11 : j ≤ 11 := by omega
    have h12 : j ≤ 12 := by omega
    rw [rel j, ih h12, hs j h11, Int.mul_zero, Int.zero_add]

theorem exactSaturation (active masks mismatches : Nat)
    (ha : 14 ≤ active) (hr : masks=2) (hm : 3 ≤ mismatches)
    (hw : active+masks+mismatches ≤ 19) :
    active=14 ∧ mismatches=3 := by omega

theorem truePrimitiveBudgets :
    1+7≤11 ∧ 1+4+6=11 ∧ 5+4+2=11 ∧ 4+3+4=11 ∧
    4+7=11 ∧ 6+5=11 ∧ 14>7 ∧ 3+2=5 ∧ 4+2=6 := by decide

end RKCert.Research.ERK12.SilentPoleAxes
