module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataSigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReadS
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadJs
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadsigma {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphsigma=evaluate u g ressigma :=
  read_sub_of (f:=graphS) (k:=graphJS) (a:=resS) (b:=resJS) (c:=ressigma) h (columnReadS u g h) (smallReadJS u g h)
    (by decide : regularNegMods.normal (minus resS resJS)=ressigma)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
