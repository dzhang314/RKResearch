module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveOppositeClockDegree
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSimpleResultantFloor

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The two simple branches with fixed padding. Only the I3
opposite-degree cap remains as a premise. -/
theorem actual_quadratic_simple_pair_resultant_floor_of_I3_cap (a b : K)
    (ha : a ^ 2 = 2) (hb : b ^ 2 = 3)
    (degI : (archiveOppositeI3 (X : K[X]) (C (1 + a))).natDegree ≤ 252) :
    (X : K[X]) ^ 92 ∣ (archiveOppositeS (X : K[X]) (C (1 + a))).resultant
      (archiveOppositeI3 (X : K[X]) (C (1 + a))) 18 252 :=
  actual_quadratic_simple_pair_resultant_floor a b ha hb (archive_opposite_S_natDegree_le_18 _ _) degI

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
