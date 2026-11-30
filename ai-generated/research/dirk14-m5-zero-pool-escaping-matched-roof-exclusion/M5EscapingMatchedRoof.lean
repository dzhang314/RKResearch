module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5EscapingMatchedRoof

open Lean.Grind

variable {R : Type} [CommRing R]

theorem reverseShearInverse (u v c : R) :
    v-c*u+c*u=v := by
  grind only

theorem reverseShearKillsOrdinary (u v c : R) (h : c*u=v) :
    v-c*u=0 := by
  grind only

theorem reverseShearCommutesAtSameClock (y u v c : R) :
    y*(v-c*u) = y*v-c*(y*u) := by
  grind only

theorem replacementPreservesProduct (a b c : R) :
    a*(b-c)+a*c=a*b := by
  grind only

theorem firstFiveAnchoredDegree :
    (1:Nat)+1=2 ∧ 2+1=3 ∧ 3+1=4 ∧ 4+1=5 ∧ 5+1=6 := by decide

end RKResearch.DIRK14.M5EscapingMatchedRoof

#print axioms RKResearch.DIRK14.M5EscapingMatchedRoof.reverseShearInverse
#print axioms RKResearch.DIRK14.M5EscapingMatchedRoof.reverseShearKillsOrdinary
#print axioms RKResearch.DIRK14.M5EscapingMatchedRoof.reverseShearCommutesAtSameClock
