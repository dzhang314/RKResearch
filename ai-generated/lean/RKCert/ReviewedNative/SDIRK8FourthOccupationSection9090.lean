module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section9090 : SectionData :=
  ⟨9090,4647,[692,6611,3266,7927,12,6789,4252,1],[7184,8513,2702,3602,7495,3260,3340]⟩

set_option maxRecDepth 2048 in
theorem section9090_forward_inverse : small section9090 (invExpr section9090 false 0)=[1] := by
  decide

theorem section9090_checked :
    (carrierPolynomial.map (sectionAt section9090.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section9090.opening))
        ((clockPolynomial false 0).map (sectionAt section9090.opening)) :=
  section_checked section9090 false 0 (by decide) (by decide) (by decide) section9090_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
