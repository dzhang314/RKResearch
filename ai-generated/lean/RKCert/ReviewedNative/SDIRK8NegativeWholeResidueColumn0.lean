module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeResidueLead

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay RegularClock.FrontClock.Split337

/-- Reading one column independently bounds the cost of elaboration. -/
def wholeColumnL (i : Fin 7) : ZP :=
  SmallResidue.normalize 1213 wholeDiagonalData 70 (wholeCarrierMonic.getD i [])

def wholeColumnR (i : Fin 7) : ZP :=
  SmallResidue.normalize 1213 wholeDiagonalData 70
    (IntegerPolyRootReplay.mul wholeLeadInverse (carrierData.getD i []))

set_option maxRecDepth 4096 in
theorem whole_col0 : wholeColumnL 0=wholeColumnR 0 := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
