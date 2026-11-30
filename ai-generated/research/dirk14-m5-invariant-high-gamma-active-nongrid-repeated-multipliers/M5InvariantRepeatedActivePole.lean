module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantRepeatedActivePole

open Lean.Grind

variable {R : Type} [CommRing R]

theorem positiveFirstPivot (s : R) : s^2-6*s+17=(s-3)^2+8 := by
  grind only

theorem positiveSecondPivot (s : R) : 4*(s^2-5*s+10)=(2*s-5)^2+15 := by
  grind only

theorem continuedGauge (M₀ M₁ J₀ J₁ K₀ K₁ u η : R)
    (h₀ : M₀=u*(J₀-2*η*K₀)) (h₁ : M₁=u*(J₁-2*η*K₁)) :
    M₀*K₁-M₁*K₀=u*(J₀*K₁-J₁*K₀) ∧
    J₀*M₁-J₁*M₀=(-2*η)*u*(J₀*K₁-J₁*K₀) := by
  grind only

theorem endpointSquare (X Y η : R) (h : Y = -2*η*X) :
    (2*X+Y)^2=4*X^2*(1-η)^2 := by
  grind only

theorem homogeneousRoot (d q₂ q₁ q₀ η X Y : R) (h : Y = -2*η*X) :
    -d*Y^3+q₂*Y^2*X-q₁*Y*X^2+q₀*X^3 =
    X^3*(8*d*η^3+4*q₂*η^2+2*q₁*η+q₀) := by
  grind only

end RKResearch.DIRK14.M5InvariantRepeatedActivePole

#print axioms RKResearch.DIRK14.M5InvariantRepeatedActivePole.positiveFirstPivot
#print axioms RKResearch.DIRK14.M5InvariantRepeatedActivePole.continuedGauge
#print axioms RKResearch.DIRK14.M5InvariantRepeatedActivePole.homogeneousRoot
