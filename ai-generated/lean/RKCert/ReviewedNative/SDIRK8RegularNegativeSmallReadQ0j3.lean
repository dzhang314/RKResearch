module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateQ0j3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadQ0
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadJ3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadQ0J3 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphQ0J3=evaluate u g resQ0J3 :=
  read_mul_of_packed (f:=graphQ0) (k:=graphJ3) (a:=resQ0) (b:=resJ3) (c:=resQ0J3)
    (stride:=567) (base:=2^32) (w:=witQ0J3) h
    (smallReadQ0 u g h) (smallReadJ3 u g h) small_checked_Q0J3

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
