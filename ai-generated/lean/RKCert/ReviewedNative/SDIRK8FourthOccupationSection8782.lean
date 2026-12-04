module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationPilot8782

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

theorem section8782_checked :
    (carrierPolynomial.map (sectionAt section8782.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section8782.opening))
        ((clockPolynomial false 2).map (sectionAt section8782.opening)) :=
  section_checked section8782 false 2 (by decide) (by decide) (by decide) section8782_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
