module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateRed2tail
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed2s
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReadJ
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadred2Tail {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphred2Tail=evaluate u g resred2Tail :=
  read_mul_of_packed (f:=graphred2s) (k:=graphJ) (a:=resred2s) (b:=resJ) (c:=resred2Tail)
    (stride:=567) (base:=2^32) (w:=witred2Tail) h
    (smallReadred2s u g h) (columnReadJ u g h) small_checked_red2Tail

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
