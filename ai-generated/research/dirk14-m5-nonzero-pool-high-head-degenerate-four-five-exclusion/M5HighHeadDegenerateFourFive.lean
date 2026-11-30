module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateFourFive

open Lean.Grind

def Δ {K : Type} [CommRing K] (R : K) : K := 5*R^2-5*R+1
def Snum {K : Type} [CommRing K] (R : K) : K := 35*R^2-37*R+8
def Tnum {K : Type} [CommRing K] (R : K) : K := 7*R^2-8*R+2

theorem cramerNumerators {K : Type} [CommRing K] (R S T : K)
    (p : (5*R-3)*S+(5-10*R)*T=3*R-2)
    (q : (14-21*R)*S+(35*R-21)*T=10-14*R) :
    7*Δ R*S=Snum R ∧ 7*Δ R*T=Tnum R := by
  unfold Δ Snum Tnum
  constructor
  · calc
      7*(5*R^2-5*R+1)*S =
          (5-10*R)*((14-21*R)*S+(35*R-21)*T)
            -(35*R-21)*((5*R-3)*S+(5-10*R)*T) := by grind only
      _ = (5-10*R)*(10-14*R)-(35*R-21)*(3*R-2) := by rw [p,q]
      _ = 35*R^2-37*R+8 := by grind only
  · calc
      7*(5*R^2-5*R+1)*T =
          (14-21*R)*((5*R-3)*S+(5-10*R)*T)
            -(5*R-3)*((14-21*R)*S+(35*R-21)*T) := by grind only
      _ = (14-21*R)*(3*R-2)-(5*R-3)*(10-14*R) := by rw [p,q]
      _ = 7*R^2-8*R+2 := by grind only

theorem firstNumeratorAtSingular {K : Type} [CommRing K] (R : K) :
    Snum R=7*Δ R+1-2*R := by
  unfold Snum Δ
  grind only

theorem halfDiscriminant {K : Type} [CommRing K] (R : K) (half : 2*R=1) :
    4*Δ R= -1 := by
  unfold Δ
  have hp : 4*R^2=1 := calc
    4*R^2=(2*R)*(2*R) := by grind only
    _=1 := by rw [half]; grind only
  grind only

def innerPrimitive {K : Type} [CommRing K] (R S T : K) : K :=
  (-3*R^2+5*R)*S+(5*R-10)*T+2*R^3-3*R^2

theorem otherPrimitiveEliminant {K : Type} [CommRing K] (R S T : K)
    (s : 7*Δ R*S=Snum R) (t : 7*Δ R*T=Tnum R) :
    7*Δ R*innerPrimitive R S T=10*(R-1)^3*(7*R^2-7*R+2) := by
  calc
    7*Δ R*innerPrimitive R S T =
      (-3*R^2+5*R)*(7*Δ R*S)+(5*R-10)*(7*Δ R*T)+7*Δ R*(2*R^3-3*R^2) := by
        unfold innerPrimitive
        grind only
    _ = (-3*R^2+5*R)*Snum R+(5*R-10)*Tnum R+7*Δ R*(2*R^3-3*R^2) := by
        rw [s,t]
    _ = _ := by unfold Δ Snum Tnum; grind only

theorem positiveQuadraticForm {K : Type} [CommRing K] (R : K) :
    4*(7*R^2-7*R+2)=7*(2*R-1)^2+1 := by
  grind only

end RKResearch.DIRK14.M5HighHeadDegenerateFourFive

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateFourFive.cramerNumerators
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateFourFive.otherPrimitiveEliminant
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateFourFive.positiveQuadraticForm
