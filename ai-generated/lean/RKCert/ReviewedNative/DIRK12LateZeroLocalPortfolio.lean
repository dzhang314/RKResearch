module

public import RKCert.ReviewedNative.LocalUnitPortfolio
public import RKCert.ReviewedNative.DIRK12RationalBooleSeventeenFlag
public import RKCert.ReviewedNative.DIRK12LateZeroSeventeenFlag

@[expose] public section

namespace RKResearch.Certified.DIRK12LateZeroLocalPortfolio
open RKResearch RKResearch.DIRK12LocalPortfolio
open scoped Matrix

/-- The two actual 17-stage literals cover all admissible local coefficient
rings outside the residual characteristics 13, 17 and 23. -/
theorem exact17 (R : Type*) [CommRing R] [IsLocalRing R]
    (hF : IsUnit (Nat.factorial 12 : R)) (hP : IsUnit (13 * 17 * 23 : R)) :
    ∃ (U : Matrix (Fin 17) (Fin 17) R) (w : Fin 17 → R),
      U.IsLowerTriangular ∧ U 0 0 = 0 ∧ (24:R) * U 1 1 = 1 ∧
      HasOrder 12 U w ∧ ¬ HasOrder 13 U w := by
  rcases one_denominator_is_unit R hF hP with h | h
  · apply DIRK12RationalBooleSeventeenFlag.exists_exact_localization
    rw [show DIRK12RationalBooleSeventeenFlag.D = (oldDen : Int) by decide +kernel,
      Int.cast_natCast]
    exact h
  · apply DIRK12LateZeroSeventeenFlag.exists_exact_localization
    rw [show DIRK12LateZeroSeventeenFlag.D = (lateDen : Int) by decide +kernel,
      Int.cast_natCast]
    exact h

end RKResearch.Certified.DIRK12LateZeroLocalPortfolio

#print axioms RKResearch.Certified.DIRK12LateZeroLocalPortfolio.exact17
