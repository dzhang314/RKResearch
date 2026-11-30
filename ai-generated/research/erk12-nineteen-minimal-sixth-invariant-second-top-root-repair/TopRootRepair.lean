module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TopRootRepair

theorem rootBoundary (a remaining : Nat) (high : 9 < a)
    (cost : a+remaining=11) :
    (a=10 ∧ remaining=1) ∨ (a=11 ∧ remaining=0) := by omega

theorem gradeTenNonUnary (a other : Nat) (atLeastOneOther : 0 < other)
    (cost : a+other=10) : a ≤ 9 := by omega

theorem truePayment : 1+10=11 ∧ 2+9=11 ∧ 3+8=11 := by decide

theorem twoTargetBalance (a b v w x z lambda : Int)
    (mass : a*v+b*w=0) (marked : a*x*v+b*z*w=lambda) :
    a*(1-x)*v+b*(1-z)*w= -lambda := by grind

theorem mixedAndUnaryRepair (lambda alpha advance : Int) :
    -(lambda*alpha) + lambda*(advance+alpha) = lambda*advance := by
  grind

end RKCert.Research.ERK12.TopRootRepair
