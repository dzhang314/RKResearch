module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRedsum01
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed0
public import RKCert.ReviewedNative.SDIRK8RegularNegativeSmallReadRed1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option maxRecDepth 8192 in
theorem smallReadredsum01 {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) :
    Kronecker.value u g graphredsum01=evaluate u g resredsum01 :=
  read_add_of (f:=graphred0) (k:=graphred1) (a:=resred0) (b:=resred1) (c:=resredsum01) h (smallReadred0 u g h) (smallReadred1 u g h)
    (by decide : regularNegMods.normal (plus resred0 resred1)=resredsum01)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
