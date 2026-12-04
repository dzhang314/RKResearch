module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateQ1sigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadQ1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadQ1sigma {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphQ1sigma=evaluate u g resQ1sigma :=
  read_mul_of_packed (f:=graphQ1) (k:=graphsigma) (a:=resQ1) (b:=ressigma) (c:=resQ1sigma)
    (stride:=567) (base:=2^32) (w:=witQ1sigma) h
    (smallReadQ1 u g h) (smallReadsigma u g h) small_checked_Q1sigma

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
