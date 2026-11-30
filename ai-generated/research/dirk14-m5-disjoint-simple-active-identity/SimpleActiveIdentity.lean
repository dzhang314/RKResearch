module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.SimpleActiveIdentity

open Lean.Grind
variable {K : Type} [CommRing K]

theorem ordinaryCompensation (bE bL wE wL beta : K)
    (sum : bE+bL=beta) (moment : bE*wE+bL*wL=0) :
    bL*(wL-wE)= -(beta*wE) := by
  have h := congrArg (fun t : K => t*wE) sum
  grind only

theorem signedCompensation (qE qL wE wL moment : K)
    (sum : qE+qL=0) (m : qE*wE+qL*wL=moment) :
    qL*(wL-wE)=moment := by
  have h := congrArg (fun t : K => t*wE) sum
  grind only

end RKResearch.DIRK14.M5.SimpleActiveIdentity

#print axioms RKResearch.DIRK14.M5.SimpleActiveIdentity.ordinaryCompensation
#print axioms RKResearch.DIRK14.M5.SimpleActiveIdentity.signedCompensation
