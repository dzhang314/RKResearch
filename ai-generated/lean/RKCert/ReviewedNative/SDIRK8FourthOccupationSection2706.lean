module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

def section2706 : SectionData :=
  ⟨2706,6364,[9022,2911,8270,9152,93,974,5177,1],[5527,7443,8402,7879,8766,4134,2005]⟩

set_option maxRecDepth 2048 in
theorem section2706_forward_inverse : small section2706 (invExpr section2706 false 0)=[1] := by
  decide

theorem section2706_checked :
    (carrierPolynomial.map (sectionAt section2706.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt section2706.opening))
        ((clockPolynomial false 0).map (sectionAt section2706.opening)) :=
  section_checked section2706 false 0 (by decide) (by decide) (by decide) section2706_forward_inverse

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
