module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FullFifthLate

theorem actualWordCaps : 4+5=9 ∧ 1+3+1=5 ∧ 2+2=4 ∧
    1+1+2=4 ∧ 1+2+1=4 ∧ 4+6≤11 := by decide

theorem fullRankReveals (n later anchor : Nat)
    (sites : 12 ≤ n) (tail : later ≤ 3) (origin : anchor ≤ 1) :
    8 ≤ n-later-anchor := by omega

theorem fourSlotsPaid (p j : Nat) (before : p < j) (last : j ≤ 4) :
    p+1 ≤ 4 := by omega

theorem pureMarkerUnit (b y : Int) (bLive : b ≠ 0) (zero : b*y=0) :
    y=0 := (Int.mul_eq_zero.mp zero).resolve_left bLive

end RKCert.Research.ERK12.FullFifthLate
