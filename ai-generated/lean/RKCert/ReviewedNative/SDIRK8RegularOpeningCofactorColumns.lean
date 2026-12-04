module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataA0
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataA1
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataA2
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataA3
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataBR
public import RKCert.ReviewedNative.BivariatePackedColumnCertificate
public import RKCert.ReviewedNative.SDIRK8RegularOpeningProjectionModels

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay NativePencilProjection

def regularCofactorA : List ZP := regularCofactorA0++regularCofactorA1++
  regularCofactorA2++regularCofactorA3

def regularColumnCheck (n : ℕ) : Bool :=
  Packing.equalCheck (2^576)
    (sumProductColumn regularCofactorA regularCofactorB evenColumns discriminantColumns n)
    (.atom (if n=0 then regularRawR else []))

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
