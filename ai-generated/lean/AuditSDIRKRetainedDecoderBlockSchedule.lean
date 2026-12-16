module

import RKCert.ReviewedNative.SDIRKRetainedDecoderBlockSchedule

open RKResearch.Certified.SDIRKRetainedDecoder
private theorem sqrt20 : Nat.sqrt 20 = 4 :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide : 20<5*5)))
    (Nat.le_sqrt.mpr (by decide : 4*4≤20))
private theorem sqrt36 : Nat.sqrt 36 = 6 :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide : 36<7*7)))
    (Nat.le_sqrt.mpr (by decide : 6*6≤36))
private theorem widthOne (eps : ℕ) : scheduleWidth eps 5 1 = blockWidth 5 eps 1 := by
  have b : blockLength 5 1=1 := by rw [blockLength_eq (by decide)]; change min (Nat.sqrt 20) 1=1; rw [sqrt20,min_eq_right (by decide : (1 : ℕ)≤4)]
  rw [scheduleWidth.eq_1,dite_eq_right (by decide : ¬ (1 : ℕ)=0),b]
  change blockWidth 5 eps 1+scheduleWidth eps 6 0 = _
  rw [scheduleWidth.eq_1]
  simp
private theorem widthTwo (eps : ℕ) : scheduleWidth eps 5 5 =
    blockWidth 5 eps 4+blockWidth 9 eps 1 := by
  have b : blockLength 5 5=4 := by rw [blockLength_eq (by decide)]; change min (Nat.sqrt 20) 5=4; rw [sqrt20,min_eq_left (by decide : (4 : ℕ)≤5)]
  have b' : blockLength 9 1=1 := by rw [blockLength_eq (by decide)]; change min (Nat.sqrt 36) 1=1; rw [sqrt36,min_eq_right (by decide : (1 : ℕ)≤6)]
  rw [scheduleWidth.eq_1,dite_eq_right (by decide : ¬ (5 : ℕ)=0),b]
  change blockWidth 5 eps 4+scheduleWidth eps 9 1 = _
  rw [scheduleWidth.eq_1,dite_eq_right (by decide : ¬ (1 : ℕ)=0),b']
  change blockWidth 5 eps 4+(blockWidth 9 eps 1+scheduleWidth eps 10 0) = _
  rw [scheduleWidth.eq_1]
  simp
example : scheduleWidth 0 5 1 = 17 := by rw [widthOne]; decide
example : scheduleWidth 1 5 1 = 19 := by rw [widthOne]; decide
example : scheduleWidth 0 5 5 = 82 := by rw [widthTwo]; decide
example : scheduleWidth 1 5 5 = 89 := by rw [widthTwo]; decide
private def twoBankCost (eps B : ℕ) : ℕ := 2*B*(B+eps)
example : blockWidth 5 0 4 twoBankCost = 65 := by decide
example : blockWidth 5 1 4 twoBankCost = 74 := by decide

#print axioms ClosedPrefix.padDecoder
#print axioms ClosedPrefix.hasOrder_pad
#print axioms closedPrefix_fastFold
#print axioms probe_guards
#print axioms lift_guards
#print axioms blockWidth_exact
#print axioms scheduleWidth_le_charge
#print axioms executeSchedule
#print axioms executeFromEightOrNine
