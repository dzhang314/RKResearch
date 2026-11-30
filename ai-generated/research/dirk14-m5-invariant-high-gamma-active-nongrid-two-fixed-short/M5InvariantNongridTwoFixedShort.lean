module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantNongridTwoFixedShort

open Lean.Grind

variable {R : Type} [CommRing R]

theorem repeatParameter (p₁ p₂ u eta : R)
    (h₁ : p₁ = -u*eta) (h₂ : p₂=u) :
    p₁+p₂*eta=0 := by
  grind only

theorem spanDeterminant (r₁ r₂ r₃ a₁ a₂ a₃ b₁ b₂ b₃ x y : R)
    (h₁ : r₁=x*a₁+y*b₁) (h₂ : r₂=x*a₂+y*b₂) (h₃ : r₃=x*a₃+y*b₃) :
    r₁*(a₂*b₃-a₃*b₂)-r₂*(a₁*b₃-a₃*b₁)+r₃*(a₁*b₂-a₂*b₁)=0 := by
  grind only

def exact1237 : List (List Int) := [[142, 147, 111, 495], [910, 1042, 765, 1087], [561, 424, 673, 673], [329, 1130, 1148, 711], [1052, 821, 557, 414], [734, 543, 474, 883]]

theorem fixedPivots :
    exact1237.length=6 ∧ exact1237.all (fun r => r.length==4 && r.all (· != 0))=true := by
  decide

end RKResearch.DIRK14.M5InvariantNongridTwoFixedShort

#print axioms RKResearch.DIRK14.M5InvariantNongridTwoFixedShort.repeatParameter
#print axioms RKResearch.DIRK14.M5InvariantNongridTwoFixedShort.spanDeterminant
#print axioms RKResearch.DIRK14.M5InvariantNongridTwoFixedShort.fixedPivots
