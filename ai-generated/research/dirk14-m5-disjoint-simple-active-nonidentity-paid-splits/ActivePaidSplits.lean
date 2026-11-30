module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ActivePaidSplits

open Lean.Grind
variable {K : Type} [CommRing K]

theorem paidJet (k dk q dq r dr w : K)
    (value : k=q*r) (deriv : q*dr=dk-dq*r+w*r) :
    k-q*r=0 ∧ dk-(dq*r+q*dr)= -(w*r) := by
  constructor <;> grind only

theorem fixedSharedPole (fg t f gamma x q w k : K)
    (hF : f*q= -(w*k)) (hG : fg=t*f+gamma*x*q) :
    fg*q=t*(-(w*k))+gamma*x*q*q := by
  have h := congrArg (fun z : K => z*q) hG
  grind only

end RKResearch.DIRK14.M5.ActivePaidSplits

#print axioms RKResearch.DIRK14.M5.ActivePaidSplits.paidJet
#print axioms RKResearch.DIRK14.M5.ActivePaidSplits.fixedSharedPole
