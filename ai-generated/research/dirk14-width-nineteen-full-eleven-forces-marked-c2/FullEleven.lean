module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.FullEleven

theorem saturatedCubic (m₃ m₄ m₅ m₆ : Nat)
    (start : 1≤m₃) (s₃ : m₃<m₄) (s₄ : m₄<m₅) (s₅ : m₅<m₆)
    (cap : m₆≤4) : m₃=1 ∧ m₄=2 ∧ m₅=3 ∧ m₆=4 := by omega

theorem forcedMark (e₇ m₆ loss : Nat)
    (space : e₇+m₆+loss=19) (lo : 14≤e₇) (notCubic : 5≤m₆) :
    e₇=14 ∧ m₆=5 ∧ loss=0 := by omega

end RKResearch.DIRK14.FullEleven

#print axioms RKResearch.DIRK14.FullEleven.saturatedCubic
#print axioms RKResearch.DIRK14.FullEleven.forcedMark
