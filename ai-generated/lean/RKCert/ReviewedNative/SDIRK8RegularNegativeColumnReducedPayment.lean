module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedSmallWholePilot
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRedtrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

theorem regular_negative_residue_inverse {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    evaluate u g resinverse*Kronecker.value u g graphredtrace=1 := by
  have e := read_packed_product h checked_reduced_inverse_small_whole
  have one : evaluate u g [[1]]=1 := by
    simp only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  rw [smallReadredtrace u g h]
  rwa [one] at e

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
