module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.OriginalIngress

theorem strictFourGains (e₇ e₈ e₉ e₁₀ e₁₁ : Nat)
    (l : 14 ≤ e₇) (g₇ : e₇ < e₈) (g₈ : e₈ < e₉)
    (g₉ : e₉ < e₁₀) (g₁₀ : e₁₀ < e₁₁) (u : e₁₁ ≤ 19) :
    (e₇=15 ∧ e₈=16 ∧ e₉=17 ∧ e₁₀=18 ∧ e₁₁=19) ∨
    (e₇=14 ∧ e₈=15 ∧ e₉=16 ∧ e₁₀=17 ∧ e₁₁=18) ∨
    (e₇=14 ∧ e₈=16 ∧ e₉=17 ∧ e₁₀=18 ∧ e₁₁=19) ∨
    (e₇=14 ∧ e₈=15 ∧ e₉=17 ∧ e₁₀=18 ∧ e₁₁=19) ∨
    (e₇=14 ∧ e₈=15 ∧ e₉=16 ∧ e₁₀=18 ∧ e₁₁=19) ∨
    (e₇=14 ∧ e₈=15 ∧ e₉=16 ∧ e₁₀=17 ∧ e₁₁=19) := by omega

theorem pureAnchored (f₆ f₇ : Nat) (lo : 5≤f₆) (g : f₆<f₇)
    (hi : f₇≤7) :
    (f₆=5 ∧ f₇=6) ∨ (f₆=5 ∧ f₇=7) ∨ (f₆=6 ∧ f₇=7) := by omega

theorem pureUnanchored (f₃ f₆ f₇ escape e₇ : Nat)
    (lo : 2≤f₃) (six : f₃+4≤f₆) (cap : f₆≤6) (g : f₆<f₇)
    (one : escape≤1) (rank : e₇+escape=f₇+8) (rlo : 14≤e₇) (rhi : e₇≤15) :
    f₃=2 ∧ f₆=6 ∧ ((f₇=7 ∧ escape=1 ∧ e₇=14) ∨
                    (f₇=7 ∧ escape=0 ∧ e₇=15) ∨
                    (f₇=8 ∧ escape=1 ∧ e₇=15)) := by omega

end RKResearch.DIRK14.OriginalIngress

#print axioms RKResearch.DIRK14.OriginalIngress.strictFourGains
#print axioms RKResearch.DIRK14.OriginalIngress.pureAnchored
#print axioms RKResearch.DIRK14.OriginalIngress.pureUnanchored

