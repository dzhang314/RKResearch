module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section5990 : SectionData :=
  ⟨5990,2671,[7643,5838,9366,3558,2579,3464,6099,1],[1442,2023,4047,5878,9407,1802,4674]⟩

set_option maxRecDepth 2048 in
theorem section5990_forward_inverse : small section5990 (invExpr section5990 false 1)=[1] := by
  decide

theorem section5990_checked :
    (carrierPolynomial.map (sectionAt section5990.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section5990.opening))
        ((clockPolynomial false 1).map (sectionAt section5990.opening)) :=
  section_checked section5990 false 1 (by decide) (by decide) (by decide) section5990_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
