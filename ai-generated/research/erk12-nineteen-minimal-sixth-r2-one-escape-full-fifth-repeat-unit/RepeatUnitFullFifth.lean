module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.RepeatUnitFullFifth

theorem repairPosition (a : Nat) (notFirst : 2 ≤ a) :
    a=2 ∨ a=3 ∨ 4 ≤ a := by omega

theorem fourSlotAdvance (s advances : Nat)
    (physical : s+advances ≤ 4) (shift : 3 ≤ advances) :
    s ≤ 1 := by omega

theorem unitCostFour (b y : Int) (unit : y=0) :
    b*y^4=0 := by simp [unit]

theorem paidDistinctMarkers (n later anchorCount : Nat)
    (pools : 12 ≤ n) (tail : later ≤ 3) (anchor : anchorCount ≤ 1) :
    8 ≤ n-later-anchorCount := by omega

theorem firstUnitCalibration (t y r : Int)
    (fill : 2*(t-y) = r*y^2+2*t-y) (nonunit : y ≠ 0) :
    r*y = -1 := by
  have h : y*(r*y+1)=0 := by grind
  have h' := (Int.mul_eq_zero.mp h).resolve_left nonunit
  omega

end RKCert.Research.ERK12.RepeatUnitFullFifth
