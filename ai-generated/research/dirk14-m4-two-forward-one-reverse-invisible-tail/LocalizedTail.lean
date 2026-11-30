module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4TwoForwardTail

open Lean.Grind

variable {K : Type} [CommRing K]

theorem visibleProduct (g s p qw qw2 uq : K)
    (square : qw2=p*qw) (terminal : uq= -g*qw-s*qw2) :
    uq= -(g+s*p)*qw := by grind only

theorem sameClockTwoClasses (q1 q2 u1 u2 : K)
    (kernel : q1*u1+q2*u2=0) (first : q1=0) :
    q2*u2=0 := by grind only

theorem paidGradeCounts :
    6+4=(10:Nat) ∧ 8+7+2+1=18 ∧ 18+1=19 := by decide

end RKResearch.DIRK14.M4TwoForwardTail

#print axioms RKResearch.DIRK14.M4TwoForwardTail.visibleProduct
#print axioms RKResearch.DIRK14.M4TwoForwardTail.sameClockTwoClasses
