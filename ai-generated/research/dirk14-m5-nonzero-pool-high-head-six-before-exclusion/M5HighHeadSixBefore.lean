module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadSixBefore

open Lean.Grind

theorem twoOmittedZeros {K : Type} [CommRing K]
    (a b c d l₁ l₂ l₃ l₄ : K) (h₁ : l₁=0) (h₂ : l₂=0) :
    a*l₂*l₃*l₄ + b*l₁*l₃*l₄ + c*l₁*l₂*l₄ + d*l₁*l₂*l₃=0 := by
  rw [h₁,h₂]
  grind only

theorem noZeroHeadMatch {K : Type} [CommRing K]
    (x θ P Pstar U U₀ P₀ n q₀ : K)
    (scale : Pstar=(429:K)*P)
    (atRoot : U= -P*(x+n))
    (constQ : q₀=P₀*n+U₀) :
    (x-θ)*((429:K)*U₀*P-(429:K)*P₀*U)
      = Pstar*(x-θ)*(q₀+P₀*x) := by
  rw [scale,atRoot,constQ]
  grind only

theorem guardedCoordinate {K : Type} [CommRing K]
    (L a u v : K) (guard : L*u=1) (unit : a*v=1)
    (zero : L*a*a*a=0) (nontrivial : (1:K)≠0) : False := by
  apply nontrivial
  calc
    1 = (L*u)*(a*v)*(a*v)*(a*v) := by rw [guard,unit]; grind only
    _ = (L*a*a*a)*(u*v*v*v) := by grind only
    _ = 0 := by rw [zero]; grind only

end RKResearch.DIRK14.M5HighHeadSixBefore

#print axioms RKResearch.DIRK14.M5HighHeadSixBefore.twoOmittedZeros
#print axioms RKResearch.DIRK14.M5HighHeadSixBefore.noZeroHeadMatch
#print axioms RKResearch.DIRK14.M5HighHeadSixBefore.guardedCoordinate
