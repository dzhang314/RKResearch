module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawCofactorDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSimpleResultantClockCap

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0 (rearGuard)

variable {K : Type*} [Field K] [CharZero K]

/-- The first opening guard is the same factor already paid on
the literal sample. The opposite opening remains indeterminate. -/
theorem actual_quadratic_opposite_I3_natDegree_le_252 (a b : K)
    (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (archiveOppositeI3 (X : K[X]) (C (1 + a))).natDegree ≤ 252 := by
  have hu : rearGuard (C (1 + a) : K[X]) ≠ 0 := by
    intro bad
    exact actual_quadratic_W0_stripped_guard a b ha hb (by rw [bad,zero_mul])
  exact archive_opposite_I3_X_degree_le (X : K[X]) (C (1 + a)) X_ne_zero hu

/-- Both degree caps hold for the literal padded resultant.
This floor counts only the two simple quadratic branches. -/
theorem actual_quadratic_simple_pair_resultant_floor_checked (a b : K)
    (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (X : K[X]) ^ 92 ∣ (archiveOppositeS (X : K[X]) (C (1 + a))).resultant
      (archiveOppositeI3 (X : K[X]) (C (1 + a))) 18 252 :=
  actual_quadratic_simple_pair_resultant_floor_of_I3_cap a b ha hb
    (actual_quadratic_opposite_I3_natDegree_le_252 a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
