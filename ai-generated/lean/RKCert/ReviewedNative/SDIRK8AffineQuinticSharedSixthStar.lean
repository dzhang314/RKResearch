module

public import Init

/-! Necessary determinant without a leading-slope division, and exact outgoing norm units. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSixthStar
theorem commonLinearDet (a b c d n : Int) (h : a*n+b=0) (k : c*n+d=0) :
    a*d-b*c=0 := by
  have hb : b = -(a*n) := by omega
  have hd : d = -(c*n) := by omega
  rw [hb, hd, Int.mul_neg, Int.neg_mul]
  simp [Int.mul_left_comm, Int.mul_comm]
def normUnit (w i a : Nat) : Bool :=
  decide (0 < w ∧ w < 1009 ∧ 0 < i ∧ i < 1009 ∧ w*i=1+1009*a)
theorem unit0 : normUnit 502 605 301 = true := by decide
theorem unit1 : normUnit 697 857 592 = true := by decide
theorem unit2 : normUnit 271 592 159 = true := by decide
theorem unit3 : normUnit 860 623 531 = true := by decide
theorem unit4 : normUnit 796 90 71 = true := by decide
theorem unit5 : normUnit 104 456 47 = true := by decide
theorem unit6 : normUnit 766 191 145 = true := by decide
theorem unit7 : normUnit 572 725 411 = true := by decide
theorem unit8 : normUnit 764 696 527 = true := by decide
theorem unit9 : normUnit 197 210 41 = true := by decide
theorem unit10 : normUnit 12 925 11 = true := by decide
theorem unit11 : normUnit 953 18 17 = true := by decide
theorem unit12 : normUnit 202 5 1 = true := by decide
theorem unit13 : normUnit 28 973 27 = true := by decide
theorem unit14 : normUnit 597 120 71 = true := by decide
theorem unit15 : normUnit 880 219 191 = true := by decide
theorem unit16 : normUnit 600 523 311 = true := by decide
theorem unit17 : normUnit 966 657 629 = true := by decide
theorem unit18 : normUnit 203 169 34 = true := by decide
theorem unit19 : normUnit 416 114 47 = true := by decide
theorem unit20 : normUnit 866 127 109 = true := by decide
theorem unit21 : normUnit 612 948 575 = true := by decide
end RKCert.Portable.SDIRK8AffineQuinticSharedSixthStar
end
