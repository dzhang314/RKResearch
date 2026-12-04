module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section1068 : SectionData :=
  ⟨1068,5109,[6307,1804,3955,3152,1366,6452,8167,1],[695,7699,303,7861,3765,4414,8700]⟩

set_option maxRecDepth 2048 in
theorem section1068_forward_inverse : small section1068 (invExpr section1068 false 1)=[1] := by
  decide

theorem section1068_checked :
    (carrierPolynomial.map (sectionAt section1068.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section1068.opening))
        ((clockPolynomial false 1).map (sectionAt section1068.opening)) :=
  section_checked section1068 false 1 (by decide) (by decide) (by decide) section1068_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
