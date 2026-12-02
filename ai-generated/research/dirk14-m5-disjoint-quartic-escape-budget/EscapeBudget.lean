module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.EscapeBudget

open Lean.Grind

theorem leadingFlux {K : Type} [CommRing K]
    (e gamma delta first second : K)
    (read : e= -(gamma*(first+second))) (advance : second=delta*first) :
    e= -(gamma*(1+delta)*first) := by
  rw [read, advance]
  grind only

theorem latestReversePivot (i : Nat) (lo : 16 ≤ i) (beforeTerminal : i < 18) :
    i+1=17 ∨ i+1=18 := by omega

end RKResearch.DIRK14.M5.EscapeBudget

#print axioms RKResearch.DIRK14.M5.EscapeBudget.leadingFlux
#print axioms RKResearch.DIRK14.M5.EscapeBudget.latestReversePivot
