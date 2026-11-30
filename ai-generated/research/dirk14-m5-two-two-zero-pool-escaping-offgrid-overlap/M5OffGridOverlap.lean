module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridOverlap

open Lean.Grind

variable {R : Type} [CommRing R]

theorem exactLocalizedHead (i h a b w : R)
    (ii : i*i=i) (ih : i*h=0) (iw : i*w=w) :
    i*(w+a*i+b*h)-a*i=w := by
  have ha:=congrArg (fun v : R => a*v) ii
  have hb:=congrArg (fun v : R => b*v) ih
  grind only

theorem firstCubicPremise (a u : R) :
    3*a*a*a*a-4*(a+u)*a*a*a+6*(a*u)*a*a=a*a*a*(2*u-a) := by
  grind only

theorem gradeArithmetic :
    (4:Nat)+5=9 ∧ 6+1=7 ∧ 7-1=6 ∧ 6+30+60+60+30=186 := by decide

end RKResearch.DIRK14.M5OffGridOverlap

#print axioms RKResearch.DIRK14.M5OffGridOverlap.exactLocalizedHead
#print axioms RKResearch.DIRK14.M5OffGridOverlap.firstCubicPremise
