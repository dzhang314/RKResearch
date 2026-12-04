module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section3691 : SectionData :=
  ⟨3691,4007,[8808,9359,1132,2351,7902,6524,8251,1],[2089,1912,7750,4258,8965,5175,2862]⟩

set_option maxRecDepth 2048 in
theorem section3691_forward_inverse : small section3691 (invExpr section3691 false 1)=[1] := by
  decide

theorem section3691_checked :
    (carrierPolynomial.map (sectionAt section3691.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section3691.opening))
        ((clockPolynomial false 1).map (sectionAt section3691.opening)) :=
  section_checked section3691 false 1 (by decide) (by decide) (by decide) section3691_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
