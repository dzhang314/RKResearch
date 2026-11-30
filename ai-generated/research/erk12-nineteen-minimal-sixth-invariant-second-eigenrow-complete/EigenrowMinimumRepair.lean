module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.EigenrowMinimumRepair

theorem causalAdvancedReceiver (p s k : Nat)
    (rowSupport : k ≤ p) (recipient : p < s) : k < s := by omega

theorem finalNonunitCannotBeSilent (b y ell : Int)
    (live : b ≠ 0) (nonunit : y ≠ 0) (last : ell = -b*y) :
    ell ≠ 0 := by
  intro h
  have z : (-b)*y=0 := last.symm.trans h
  rcases Int.mul_eq_zero.mp z with z | z
  · exact live (by omega)
  · exact nonunit z

theorem oneLaterTap (b a : Int)
    (live : b ≠ 0) (paidZero : b*a=0) : a=0 :=
  (Int.mul_eq_zero.mp paidZero).resolve_left live

theorem grades : 1+10=11 ∧ 2+9=11 ∧ 10+1=11 := by decide

end RKCert.Research.ERK12.EigenrowMinimumRepair
