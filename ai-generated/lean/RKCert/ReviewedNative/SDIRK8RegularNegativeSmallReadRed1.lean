module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateRed1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactReducedConstants
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadR1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadred1 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphred1=evaluate u g resred1 :=
  read_mul_of_packed (f:=graphfour) (k:=graphr1) (a:=resfour) (b:=resr1) (c:=resred1)
    (stride:=285) (base:=2^24) (w:=witred1) h
    (readfour u g) (smallReadr1 u g h) small_checked_red1

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
