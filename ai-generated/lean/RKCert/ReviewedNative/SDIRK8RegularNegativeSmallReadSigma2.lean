module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateSigma2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadsigma2 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphsigma2=evaluate u g ressigma2 :=
  read_mul_of_packed (f:=graphsigma) (k:=graphsigma) (a:=ressigma) (b:=ressigma) (c:=ressigma2)
    (stride:=567) (base:=2^32) (w:=witsigma2) h
    (smallReadsigma u g h) (smallReadsigma u g h) small_checked_sigma2

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
