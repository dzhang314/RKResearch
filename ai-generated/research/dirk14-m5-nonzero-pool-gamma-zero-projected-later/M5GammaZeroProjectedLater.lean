module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroProjectedLater

theorem trueQuadraticDebitFits {n : Nat} (h : 5 ≤ n) :
    max (n-3) 2 = n-3 := by
  omega

theorem projectedPositions {j : Nat} (lo : 3 ≤ j) (hi : j ≤ 6) :
    j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by
  omega

theorem lateProjectedPositions {j : Nat} (lo : 3 ≤ j) (hi : j ≤ 6)
    (not3 : j≠3) (not4 : j≠4) :
    j=5 ∨ j=6 := by
  omega

end RKResearch.DIRK14.M5GammaZeroProjectedLater

#print axioms RKResearch.DIRK14.M5GammaZeroProjectedLater.trueQuadraticDebitFits
#print axioms RKResearch.DIRK14.M5GammaZeroProjectedLater.projectedPositions
#print axioms RKResearch.DIRK14.M5GammaZeroProjectedLater.lateProjectedPositions
