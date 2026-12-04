module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateRed3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadQ3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadSigma3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadred3 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphred3=evaluate u g resred3 :=
  read_mul_of_packed (f:=graphQ3) (k:=graphsigma3) (a:=resQ3) (b:=ressigma3) (c:=resred3)
    (stride:=567) (base:=2^32) (w:=witred3) h
    (smallReadQ3 u g h) (smallReadsigma3 u g h) small_checked_red3

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
