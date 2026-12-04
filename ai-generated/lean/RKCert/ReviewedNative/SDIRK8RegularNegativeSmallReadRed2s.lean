module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateRed2s
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadQ2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadred2s {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphred2s=evaluate u g resred2s :=
  read_mul_of_packed (f:=graphQ2) (k:=graphsigma2) (a:=resQ2) (b:=ressigma2) (c:=resred2s)
    (stride:=567) (base:=2^32) (w:=witred2s) h
    (smallReadQ2 u g h) (smallReadsigma2 u g h) small_checked_red2s

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
