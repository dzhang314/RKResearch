module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateR1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadQ1sigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadJ2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadr1 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphr1=evaluate u g resr1 :=
  read_mul_of_packed (f:=graphQ1sigma) (k:=graphJ2) (a:=resQ1sigma) (b:=resJ2) (c:=resr1)
    (stride:=567) (base:=2^32) (w:=witr1) h
    (smallReadQ1sigma u g h) (smallReadJ2 u g h) small_checked_r1

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
