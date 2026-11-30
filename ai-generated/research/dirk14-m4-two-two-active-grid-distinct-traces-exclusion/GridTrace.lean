module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4GridTrace

open Lean.Grind

variable {R : Type} [CommRing R]

theorem localSplit (p u w b h q : R)
    (head : p*h=w) (clean : b+h=u) (read : q=p*u-w) :
    p*b=q := by
  have hu := congrArg (fun x : R => p*x) clean
  grind only

theorem cleanAndHeadEvaluation (p u b t s : R)
    (head : t=u+p*b) (clean : s=u) :
    t-s=p*b := by grind only

theorem sevenNumericalHeadCounts : (6:Nat)+1=7 ∧ 7-1>4 := by decide

end RKResearch.DIRK14.M4GridTrace

#print axioms RKResearch.DIRK14.M4GridTrace.localSplit
#print axioms RKResearch.DIRK14.M4GridTrace.cleanAndHeadEvaluation
