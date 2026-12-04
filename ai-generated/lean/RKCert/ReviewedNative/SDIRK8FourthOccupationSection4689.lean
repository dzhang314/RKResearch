module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section4689 : SectionData :=
  ⟨4689,1484,[8135,1672,3161,6295,9084,3347,3996,1],[956,1118,7046,4891,5446,1451,8645]⟩

set_option maxRecDepth 2048 in
theorem section4689_forward_inverse : small section4689 (invExpr section4689 false 1)=[1] := by
  decide

theorem section4689_checked :
    (carrierPolynomial.map (sectionAt section4689.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section4689.opening))
        ((clockPolynomial false 1).map (sectionAt section4689.opening)) :=
  section_checked section4689 false 1 (by decide) (by decide) (by decide) section4689_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
