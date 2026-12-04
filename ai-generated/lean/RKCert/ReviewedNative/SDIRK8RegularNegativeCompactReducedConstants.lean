module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactModuli
public import RKCert.ReviewedNative.SDIRK8RegularNegativeReducedTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337
open BivariateResidue NativePencilProjection

def restwo : Tensor := [[2]]
def resfour : Tensor := [[4]]
def reseight : Tensor := [[8]]

theorem readtwo {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g graphtwo=evaluate u g restwo := by
  change Kronecker.value u g (intC 2)=_
  simp only [intC_value,restwo,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]

theorem readfour {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g graphfour=evaluate u g resfour := by
  change Kronecker.value u g (intC 4)=_
  simp only [intC_value,resfour,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]

theorem readeight {R : Type*} [CommRing R] (u g : R) :
    Kronecker.value u g grapheight=evaluate u g reseight := by
  change Kronecker.value u g (intC 8)=_
  simp only [intC_value,reseight,evaluate,IntegerPolyRootReplay.eval,mul_zero,add_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
