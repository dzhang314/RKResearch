module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallGateJs
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactReducedConstants
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReadJ
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadJS {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphJS=evaluate u g resJS :=
  read_mul_of_packed (f:=graphtwo) (k:=graphJ) (a:=restwo) (b:=resJ) (c:=resJS)
    (stride:=285) (base:=2^16) (w:=witJS) h
    (readtwo u g) (columnReadJ u g h) small_checked_JS

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
