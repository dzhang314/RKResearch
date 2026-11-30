module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5EscapingDisjoint

open Lean.Grind

variable {R : Type} [CommRing R]

theorem quietRepairShift (x f v u theta : R) (q : theta=f-v+u) :
    x*theta=x*f-x*v+x*u ∧
    x*x*theta=x*x*f-x*x*v+x*x*u ∧
    x*x*x*theta=x*x*x*f-x*x*x*v+x*x*x*u := by
  rw [q]
  constructor
  · grind only
  constructor <;> grind only

theorem headAmplitude (v w u P U : R)
    (a : v=w+u) (b : v*v=w*P+U) (hu : u=0) (hU : U=0) :
    w*(w-P)=0 := by grind only

theorem genuineShiftGrades :
    max (4+1) (5:Nat)=5 ∧ max (4+2) 5=6 ∧ max (4+3) 5=7 := by decide

end RKResearch.DIRK14.M5EscapingDisjoint

#print axioms RKResearch.DIRK14.M5EscapingDisjoint.quietRepairShift
#print axioms RKResearch.DIRK14.M5EscapingDisjoint.headAmplitude
