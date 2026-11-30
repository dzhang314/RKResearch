module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.LocalizedPure

open Lean.Grind
variable {K : Type} [CommRing K]

theorem recurrenceStep (next prev a : K) (h : next - a*prev = 0) (hp : prev = 0) :
    next = 0 := by grind only

theorem localHeadRanks (z : Nat) (h1 : 1 ≤ z) (h3 : z ≤ 3) :
    (List.range 5).map (fun j => 8+z+(5-z)+(j+2)) = [15,16,17,18,19] := by
  have hz : z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases hz with h | h | h <;> subst z <;> decide

theorem lastLocalDegree (r : Nat) : r+4 < r+5 := by omega

end RKResearch.DIRK14.LocalizedPure

#print axioms RKResearch.DIRK14.LocalizedPure.recurrenceStep
#print axioms RKResearch.DIRK14.LocalizedPure.localHeadRanks
