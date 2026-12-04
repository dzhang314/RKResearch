module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section6273 : SectionData :=
  ⟨6273,4002,[5828,1838,263,1383,8947,9397,1146,1],[7837,7289,2061,7042,12,2921,8988]⟩

set_option maxRecDepth 2048 in
theorem section6273_forward_inverse : small section6273 (invExpr section6273 false 2)=[1] := by
  decide

theorem section6273_checked :
    (carrierPolynomial.map (sectionAt section6273.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section6273.opening))
        ((clockPolynomial false 2).map (sectionAt section6273.opening)) :=
  section_checked section6273 false 2 (by decide) (by decide) (by decide) section6273_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
