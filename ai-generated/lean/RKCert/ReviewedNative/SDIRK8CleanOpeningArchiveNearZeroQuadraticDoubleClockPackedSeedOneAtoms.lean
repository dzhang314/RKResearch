module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedTrace
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedOneData

@[expose] public section

/-! Only the two original q17 carry equalities, in ℤ.
Neither a residue operation nor q18 is needed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_double_packed_seed_one_q17_first :
    IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) (quadraticDoublePackedRadix:ℤ)-
      quadraticDoublePackedSeedOneP=(quadraticDoublePackedRadix:ℤ)^6*(-1:ℤ) := by
  decide

theorem quadratic_double_packed_seed_one_q17_second :
    IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6) (quadraticDoublePackedRadix:ℤ)-
      quadraticDoublePackedSeedOneQ=(quadraticDoublePackedRadix:ℤ)^6*(0:ℤ) := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
