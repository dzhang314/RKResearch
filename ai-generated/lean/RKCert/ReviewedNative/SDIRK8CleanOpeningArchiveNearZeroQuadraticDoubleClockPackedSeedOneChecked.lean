module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedOneAtoms
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedOneWeights
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedOneResidue

@[expose] public section

/-! The original q17/q18 suffix for one sign only. This is
not a read of q16, the prefix, or the four-image sum. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_double_packed_seed_one_checked :
    quadraticDoubleZeroImageSeed quadraticDoublePackedRootTwo quadraticDoublePackedRootThree
      quadraticDoublePackedTime=(quadraticDoublePackedSeedOneR:QuadraticDoublePackedRing) := by
  change quadraticDoubleZeroImageSeed (quadraticDoublePackedRootTwoInt:QuadraticDoublePackedRing)
    (quadraticDoublePackedRootThreeInt:QuadraticDoublePackedRing) quadraticDoublePackedTime=_
  exact quadratic_double_packed_seed_of_summaries quadraticDoublePackedRootTwoInt
    quadraticDoublePackedRootThreeInt quadraticDoublePackedSeedOneX quadraticDoublePackedSeedOneY
    quadraticDoublePackedSeedOneP quadraticDoublePackedSeedOneQ (-1) (0) quadraticDoublePackedSeedOneR
    quadratic_double_packed_seed_one_x quadratic_double_packed_seed_one_y
    quadratic_double_packed_seed_one_q17_first quadratic_double_packed_seed_one_q17_second
    quadratic_double_packed_seed_one_residue

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
