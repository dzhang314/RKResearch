module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section3445 : SectionData :=
  ⟨3445,5691,[3401,2677,6666,5332,3014,3591,2503,1],[4160,6561,874,4259,1579,8965,2576]⟩

set_option maxRecDepth 2048 in
theorem section3445_forward_inverse : small section3445 (invExpr section3445 false 1)=[1] := by
  decide

theorem section3445_checked :
    (carrierPolynomial.map (sectionAt section3445.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section3445.opening))
        ((clockPolynomial false 1).map (sectionAt section3445.opening)) :=
  section_checked section3445 false 1 (by decide) (by decide) (by decide) section3445_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
