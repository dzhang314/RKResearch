module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedQ18Pilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedSeedOneData

@[expose] public section

/-! One shallow signed seed reduction. All three atom values
and both affine weights are named integers, not evaluated
on a tensor or in a ZMod expression in this gate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_double_packed_seed_one_residue :
    (2*quadraticDoublePackedSeedOneP+quadraticDoublePackedSeedOneX*quadraticDoublePackedSeedOneQ+
      quadraticDoublePackedSeedOneY*quadraticDoublePackedQ18Pilot)%(quadraticDoublePackedModulus:ℤ)=
        quadraticDoublePackedSeedOneR := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
