module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4Join

theorem exhaustiveCoreRanks (k z : Nat) (hk : 1 ≤ k) (hk' : k ≤ 2)
    (hz : 1 ≤ z) (hz' : z ≤ 2) :
    (k = 1 ∧ z = 1) ∨ (k = 1 ∧ z = 2) ∨
    (k = 2 ∧ z = 1) ∨ (k = 2 ∧ z = 2) := by omega

theorem eliminate (k z : Nat)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (hz : 1 ≤ z) (hz' : z ≤ 2)
    (e11 : ¬ (k = 1 ∧ z = 1)) (e12 : ¬ (k = 1 ∧ z = 2))
    (e21 : ¬ (k = 2 ∧ z = 1)) (e22 : ¬ (k = 2 ∧ z = 2)) : False := by
  rcases exhaustiveCoreRanks k z hk hk' hz hz' with h | h | h | h
  · exact e11 h
  · exact e12 h
  · exact e21 h
  · exact e22 h

end RKResearch.DIRK14.M4Join

#print axioms RKResearch.DIRK14.M4Join.exhaustiveCoreRanks
#print axioms RKResearch.DIRK14.M4Join.eliminate
