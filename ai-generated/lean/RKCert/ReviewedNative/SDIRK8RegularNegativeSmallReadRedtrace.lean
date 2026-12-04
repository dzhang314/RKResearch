module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRedtrace
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRedsum012
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadredtrace {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphredtrace=evaluate u g resredtrace :=
  read_add_of (f:=graphredsum012) (k:=graphred3) (a:=resredsum012) (b:=resred3) (c:=resredtrace) h (smallReadredsum012 u g h) (smallReadred3 u g h)
    (by decide : regularNegMods.normal (plus resredsum012 resred3)=resredtrace)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
