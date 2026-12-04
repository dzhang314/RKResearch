module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateJ3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadJ2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReadJ
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadJ3 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphJ3=evaluate u g resJ3 :=
  read_mul_of_packed (f:=graphJ2) (k:=graphJ) (a:=resJ2) (b:=resJ) (c:=resJ3)
    (stride:=567) (base:=2^32) (w:=witJ3) h
    (smallReadJ2 u g h) (columnReadJ u g h) small_checked_J3

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
