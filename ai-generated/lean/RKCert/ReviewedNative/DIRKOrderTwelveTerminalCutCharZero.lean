module

public import RKCert.ReviewedNative.DIRKOrderTwelveTerminalCut
public import RKCert.ReviewedNative.DIRKGradeSixCharZero

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch

variable {K : Type*} [Field K] [CharZero K]

namespace OrderTwelveFifteen

/-- At least four diagonals vanish at the attained order-twelve width
over any characteristic-zero field, and at least five if C(2) fails. -/
theorem zero_sites_charZero {A : Matrix (Fin 15) (Fin 15) K} {b : Fin 15 → K}
    (ha : A.IsLowerTriangular) (ho : HasOrder 12 A b) :
    4 ≤ (zeroDiagonalSites A Finset.univ).card ∧
      (monomialStageDefect A 1 ≠ 0 → 5 ≤ (zeroDiagonalSites A Finset.univ).card) :=
  zero_sites_of_grade_six ha ho (fun _ _ tri paid => dirk_grade_six_surplus_charZero tri paid (by decide))

end OrderTwelveFifteen

end RKResearch.Certified.Graded
