module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TwoLabelRepair

theorem weightTapCancellation (eta u v : Int) :
    eta*(u*v) + (-eta)*(u*v) = 0 := by grind

theorem topUnaryCancellation (lam gamma delta eta y rho : Int) :
    (-lam*delta-eta*y*(1+rho)-lam*(gamma+delta)*rho) +
        (lam*(gamma+delta)+eta*y)*(1+rho) = lam*gamma := by
  grind

theorem crossingClockSubstitution (b lam ell c j : Int) :
    b*(1-c)-lam*ell*(1-j)-(b-lam*ell)*(1-c) =
       -lam*(ell*(c-j)) := by grind

theorem moveInertPaid (a b ell : Int) (cancel : a+b=ell)
    (low : ell=0) : -a-b=0 := by omega

theorem gradePayments :
    9+1=10 ∧ 10+1=11 ∧ 2+9=11 ∧ 3+8=11 := by decide

end RKCert.Research.ERK12.TwoLabelRepair
