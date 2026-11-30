module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantActiveAffinePole

open Lean.Grind

variable {R : Type} [CommRing R]

theorem halfClockGauge (u η v F B R₀ : R)
    (h : R₀=u*(B-η*F)) (k : v=u*(1-η)) :
    R₀-v*F=u*(B-F) ∧ R₀-v*B=η*u*(B-F) := by
  grind only

theorem firstPivot (σ : R) :
    -24*(σ-4)*(σ-5)-6*(σ-7)*(σ-6)*(σ-5)
      = -6*(σ-5)*(σ^2-9*σ+26) := by
  grind only

theorem pivotFourSquares (σ : R) :
    4*(σ^2-9*σ+26)=(2*σ-9)^2+23 := by
  grind only

theorem homogeneousRoot (d q₂ q₁ q₀ η a b : R) (h : b=a*η) :
    8*d*b^3+4*q₂*b^2*a+2*q₁*b*a^2+q₀*a^3
      = a^3*(8*d*η^3+4*q₂*η^2+2*q₁*η+q₀) := by
  grind only

theorem secondMomentTwoValues (a b m₀ m₁ m₂ : R)
    (h : m₂=(a+b)*m₁-a*b*m₀) (h₀ : m₀=0) (h₁ : m₁=0) :
    m₂=0 := by
  grind only

end RKResearch.DIRK14.M5InvariantActiveAffinePole

#print axioms RKResearch.DIRK14.M5InvariantActiveAffinePole.halfClockGauge
#print axioms RKResearch.DIRK14.M5InvariantActiveAffinePole.pivotFourSquares
#print axioms RKResearch.DIRK14.M5InvariantActiveAffinePole.homogeneousRoot
