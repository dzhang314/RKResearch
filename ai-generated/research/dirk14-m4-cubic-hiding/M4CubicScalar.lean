module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4
open Lean.Grind
variable {K : Type} [CommRing K]

def P1 (z : K) := 35*z^2-44*z+12
def P2 (z : K) := 30*z^2-35*z+8

theorem elimination (z : K) : 6*P1 z-7*P2 z=16-19*z := by
  unfold P1 P2
  grind only

theorem bezoutCleared (z : K) :
    361*P1 z-(16-19*z)*(-665*z+276)= -84 := by
  unfold P1
  grind only

theorem twoResidualsImpossible (z : K) (hp : (-84 : K) ≠ 0)
    (h1 : P1 z=0) (h2 : P2 z=0) : False := by
  have e := elimination z
  rw [h1,h2] at e
  have hz : 16-19*z=0 := by grind only
  have f := bezoutCleared z
  rw [h1,hz] at f
  exact hp (by grind only)

end RKResearch.DIRK14.M4
#print axioms RKResearch.DIRK14.M4.elimination
#print axioms RKResearch.DIRK14.M4.bezoutCleared
#print axioms RKResearch.DIRK14.M4.twoResidualsImpossible
