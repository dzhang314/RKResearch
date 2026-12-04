module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRedsum012
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRedsum01
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadredsum012 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphredsum012=evaluate u g resredsum012 :=
  read_add_of (f:=graphredsum01) (k:=graphred2) (a:=resredsum01) (b:=resred2) (c:=resredsum012) h (smallReadredsum01 u g h) (smallReadred2 u g h)
    (by decide : regularNegMods.normal (plus resredsum01 resred2)=resredsum012)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
