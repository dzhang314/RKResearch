module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4TwoForwardClosure

open Lean.Grind

variable {K : Type} [CommRing K]

theorem debitTerminalDifference (m s g u p w r coreOld coreNew : K)
    (primitive : u-m*g=p*(m*s-r)) (left : u+w*r+coreNew=0)
    (right : g+w*s+coreOld=0) :
    (m*s-r)*(p-w)+(coreNew-m*coreOld)=0 := by
  have hd := congrArg (fun z : K => m*z) right
  grind only

theorem gradeEightHeadBudget :
    (8-2-2:Nat)=4 ∧ 4 < 7-1 ∧ 4 < (7:Nat) ∧
    (7-2-2:Nat)=3 ∧ 4+3=7 := by decide

theorem consecutiveFirstNonzeroClock (s t d y : K)
    (step : t-s=1) (before : s*d=y) (after : t*d=y) :
    y=0 := by
  have h := congrArg (fun z : K => z*d) step
  grind only

end RKResearch.DIRK14.M4TwoForwardClosure

#print axioms RKResearch.DIRK14.M4TwoForwardClosure.debitTerminalDifference
#print axioms RKResearch.DIRK14.M4TwoForwardClosure.consecutiveFirstNonzeroClock
