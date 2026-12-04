module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateSigma3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadsigma3 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphsigma3=evaluate u g ressigma3 :=
  read_mul_of_packed (f:=graphsigma2) (k:=graphsigma) (a:=ressigma2) (b:=ressigma) (c:=ressigma3)
    (stride:=567) (base:=2^32) (w:=witsigma3) h
    (smallReadsigma2 u g h) (smallReadsigma u g h) small_checked_sigma3

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
