module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadFiveBefore

open Lean.Grind

theorem clearedFitRankMinor {K : Type} [CommRing K]
    (P Q h j₁ j₂ b₁ b₂ r₁ r₂ : K)
    (e₁ : P*r₁=h*j₁-Q*b₁) (e₂ : P*r₂=h*j₂-Q*b₂) :
    P*(j₁*r₂-j₂*r₁)=Q*(j₂*b₁-j₁*b₂) := by
  calc
    _ = j₁*(P*r₂)-j₂*(P*r₁) := by grind only
    _ = _ := by rw [e₁,e₂]; grind only

theorem subtractBaseline {K : Type} [CommRing K]
    (j₀ jh j₁ j₃ b₀ bh b₁ b₃ g : K)
    (j1 : j₁=j₀+jh) (j3 : j₃=g*jh)
    (b1 : b₁=b₀+bh) (b3 : b₃=g*bh) :
    j₁*b₃-j₃*b₁=g*(j₀*bh-jh*b₀) := by
  rw [j1,j3,b1,b3]
  grind only

theorem canceledHeadMatch {K : Type} [CommRing K]
    (x θ Q Q0 P P0 g r : K)
    (head : g=P) (root : Q=0)
    (src : r=(x-θ)*(Q0*P-P0*Q)) :
    r=Q0*g*(x-θ) := by
  rw [src,head,root]
  grind only

end RKResearch.DIRK14.M5HighHeadFiveBefore

#print axioms RKResearch.DIRK14.M5HighHeadFiveBefore.clearedFitRankMinor
#print axioms RKResearch.DIRK14.M5HighHeadFiveBefore.subtractBaseline
#print axioms RKResearch.DIRK14.M5HighHeadFiveBefore.canceledHeadMatch
