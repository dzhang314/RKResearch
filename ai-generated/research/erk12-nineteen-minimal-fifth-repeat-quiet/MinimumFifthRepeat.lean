module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.MinimumFifthRepeat

theorem onlyOneClockAfterFirstRepeat (f : Nat → Int)
    (j earlier later : Nat) (h₁ : earlier < later) (h₂ : later < j)
    (before : ∀ i k, i < k → k < j → f i ≠ f k) :
    f earlier ≠ f later := before earlier later h₁ h₂

theorem repeatedCopyKeepsStrict (rep peer receiver : Nat)
    (copyForward : rep ≤ peer) (tap : peer < receiver) :
    rep < receiver := by omega

theorem fourKeepTwo (labels unit lost : Nat)
    (enough : 4 ≤ labels) (unitBound : unit ≤ 1) (lostBound : lost ≤ 1) :
    2 ≤ labels-unit-lost := by omega

theorem trueMarkerPayments : 1+3+1=5 ∧ 4+7=11 ∧
    5+0=5 ∧ 2+0=2 := by decide

theorem separatorTest (a b y z : Int)
    (hy : y ≠ 0) (hz : z ≠ 0) (different : y ≠ z)
    (atY : a*y+b*y*y=0) (atZ : a*z+b*z*z=0) :
    a=0 ∧ b=0 := by
  have h₁ : y*(a+b*y)=0 := by grind
  have h₂ : z*(a+b*z)=0 := by grind
  have l₁ := (Int.mul_eq_zero.mp h₁).resolve_left hy
  have l₂ := (Int.mul_eq_zero.mp h₂).resolve_left hz
  have w : b*(y-z)=0 := by grind
  have nz : y-z ≠ 0 := by omega
  have hb := (Int.mul_eq_zero.mp w).resolve_right nz
  exact ⟨by simpa [hb] using l₁, hb⟩

end RKCert.Research.ERK12.MinimumFifthRepeat
