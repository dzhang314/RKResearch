module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateRed2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactReducedConstants
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed2tail
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadred2 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphred2=evaluate u g resred2 :=
  read_mul_of_packed (f:=graphtwo) (k:=graphred2Tail) (a:=restwo) (b:=resred2Tail) (c:=resred2)
    (stride:=285) (base:=2^16) (w:=witred2) h
    (readtwo u g) (smallReadred2Tail u g h) small_checked_red2

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
