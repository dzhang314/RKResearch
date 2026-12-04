module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootLead
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrierRow0
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrierRow1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrierRow2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrierRow3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrierRow4

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay BivariateResidue NativePencilProjection

local notation "nm" => SmallResidue.normalize 17 regularNegModulus 284

private theorem regular_neg_carrier_row5 : nm regularNegCarrierc05 =
    nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 5 [])) := by
  have h : nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 5 [])) = [1] :=
    beq_iff_eq.mp regular_neg_leading_check
  rw [h]
  rfl

/-- Assemble the same literal carrier comparison from its six checked rows.
The monic row is the already checked leading inverse. -/
theorem regular_neg_carrier_check : regularNegFibre.carrierCheck 17 evenColumns = true := by
  apply beq_iff_eq.mpr
  change [
      nm regularNegCarrierc00,
      nm regularNegCarrierc01,
      nm regularNegCarrierc02,
      nm regularNegCarrierc03,
      nm regularNegCarrierc04,
      nm regularNegCarrierc05] =
    [
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 0 [])),
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 1 [])),
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 2 [])),
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 3 [])),
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 4 [])),
      nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 5 []))]
  simp only [regular_neg_carrier_row0, regular_neg_carrier_row1, regular_neg_carrier_row2,
    regular_neg_carrier_row3, regular_neg_carrier_row4, regular_neg_carrier_row5]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
