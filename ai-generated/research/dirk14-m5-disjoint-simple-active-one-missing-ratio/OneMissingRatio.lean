module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OneMissingRatio

open Lean.Grind
variable {K : Type} [CommRing K]

theorem zeroUnitPivot (beta e l w : K)
    (pool : e+l=beta) (moment : e*w=0)
    (unit : ∃ v : K, v*w=1) :
    e=0 ∧ l=beta := by
  rcases unit with ⟨v,hv⟩
  have y := congrArg (fun z : K => v*z) moment
  constructor <;> grind only

theorem clearedOneHead (x b0 b1 a b c : K) (head : b1=x*b0) :
    c*b0^2+b*b1*b0+a*b1^2=(c+b*x+a*x^2)*b0^2 := by
  rw [head]
  grind only

end RKResearch.DIRK14.M5.OneMissingRatio

#print axioms RKResearch.DIRK14.M5.OneMissingRatio.zeroUnitPivot
#print axioms RKResearch.DIRK14.M5.OneMissingRatio.clearedOneHead
