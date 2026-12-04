module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateJ2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReadJ
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadJ2 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphJ2=evaluate u g resJ2 :=
  read_mul_of_packed (f:=graphJ) (k:=graphJ) (a:=resJ) (b:=resJ) (c:=resJ2)
    (stride:=567) (base:=2^32) (w:=witJ2) h
    (columnReadJ u g h) (columnReadJ u g h) small_checked_J2

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
