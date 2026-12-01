module

public import Init

/-! Necessary determinant without a leading-slope division, and exact outgoing norm units. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSixthArithmetic
theorem commonLinearDet (a b c d n : Int) (h : a*n+b=0) (k : c*n+d=0) :
    a*d-b*c=0 := by
  have hb : b = -(a*n) := by omega
  have hd : d = -(c*n) := by omega
  rw [hb, hd, Int.mul_neg, Int.neg_mul]
  simp [Int.mul_left_comm, Int.mul_comm]
def normUnit (w i a : Nat) : Bool :=
  decide (0 < w ∧ w < 1009 ∧ 0 < i ∧ i < 1009 ∧ w*i=1+1009*a)
theorem unit0 : normUnit 791 847 664 = true := by decide
theorem unit1 : normUnit 153 765 116 = true := by decide
theorem unit2 : normUnit 426 964 407 = true := by decide
theorem unit3 : normUnit 462 273 125 = true := by decide
theorem unit4 : normUnit 913 515 466 = true := by decide
theorem unit5 : normUnit 447 465 206 = true := by decide
theorem unit6 : normUnit 740 15 11 = true := by decide
theorem unit7 : normUnit 663 487 320 = true := by decide
theorem unit8 : normUnit 29 174 5 = true := by decide
theorem unit9 : normUnit 22 688 15 = true := by decide
theorem unit10 : normUnit 834 369 305 = true := by decide
theorem unit11 : normUnit 82 726 59 = true := by decide
theorem unit12 : normUnit 24 967 23 = true := by decide
theorem unit13 : normUnit 730 264 191 = true := by decide
theorem unit14 : normUnit 668 216 143 = true := by decide
theorem unit15 : normUnit 839 825 686 = true := by decide
end RKCert.Portable.SDIRK8AffineQuinticSharedSixthArithmetic
end
