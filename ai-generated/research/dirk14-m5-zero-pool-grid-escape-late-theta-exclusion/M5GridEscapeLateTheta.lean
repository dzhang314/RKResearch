module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GridEscapeLateTheta

open Lean.Grind

variable {R : Type} [CommRing R]

theorem allSingleOmissionsVanish
    (b₂ b₃ b₄ c₁ c₂ c₃ c₄ : R) (x : b₂=0) (y : b₃=0) :
    c₁*b₂*b₃*b₄+c₂*b₃*b₄+c₃*b₂*b₄+c₄*b₂*b₃=0 := by
  grind only

theorem otherOmissionsVanish
    (b₂ b₃ b₄ c₁ c₂ c₃ c₄ : R) (h : (b₂=0 ∧ b₄=0) ∨ (b₃=0 ∧ b₄=0)) :
    c₁*b₂*b₃*b₄+c₂*b₃*b₄+c₃*b₂*b₄+c₄*b₂*b₃=0 := by
  grind only

theorem shiftFirstHeadWeight (a y v : R) : y*v-a*v=(y-a)*v := by
  grind only

theorem coefficientTripleTiming
    (v a b c : R) (h : v=0 ∨ a=0 ∨ b=0 ∨ c=0) : v*a*b*c=0 := by
  grind only

theorem degreeBudget :
    (4:Nat)*3=12 ∧ 4*5=20 ∧ 12-3=9 ∧ 20-3=17 ∧
    4-1=3 ∧ 3-1=2 ∧ 9+17=26 ∧ 720*4=2880 := by decide

end RKResearch.DIRK14.M5GridEscapeLateTheta

#print axioms RKResearch.DIRK14.M5GridEscapeLateTheta.allSingleOmissionsVanish
#print axioms RKResearch.DIRK14.M5GridEscapeLateTheta.otherOmissionsVanish
#print axioms RKResearch.DIRK14.M5GridEscapeLateTheta.shiftFirstHeadWeight
