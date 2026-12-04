module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section3823 : SectionData :=
  ⟨3823,1757,[3987,8475,6178,2646,7911,8906,6264,1],[3764,2827,5117,4885,351,6811,390]⟩

set_option maxRecDepth 2048 in
theorem section3823_forward_inverse : small section3823 (invExpr section3823 false 2)=[1] := by
  decide

theorem section3823_checked :
    (carrierPolynomial.map (sectionAt section3823.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section3823.opening))
        ((clockPolynomial false 2).map (sectionAt section3823.opening)) :=
  section_checked section3823 false 2 (by decide) (by decide) (by decide) section3823_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
