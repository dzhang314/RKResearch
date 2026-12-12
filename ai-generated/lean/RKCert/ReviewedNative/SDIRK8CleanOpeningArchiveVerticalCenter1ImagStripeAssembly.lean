module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RealStripeAssembly

@[expose] public section

/-! The six signed imaginary stripes use only the existing strip
tables and seven shifted terms for each RHS stripe. The final
read is for the original imaginary projection, without a norm
test or factor application. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (mulImag)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneLeftImagStripBlocks : List (List (ℤ×ℕ)) :=
  [centerOneBand0ImagStrips,centerOneBand1ImagStrips,centerOneBand2ImagStrips,
   centerOneBand3ImagStrips,centerOneBand4ImagStrips,centerOneBand5ImagStrips,
   centerOneBand6ImagStrips,centerOneBand7ImagStrips,centerOneBand8ImagStrips,
   centerOneBand9ImagStrips,centerOneBand10ImagStrips,centerOneBand11ImagStrips,
   centerOneBand12ImagStrips,centerOneBand13ImagStrips,centerOneBand15ImagStrips,
   centerOneBand18ImagStrips]

def centerOneLeftImagTape : ZP :=
  centerOneStripSum (centerOneLeftImagStripBlocks.map (List.map Prod.fst))

private theorem center_one_imag_values_of_strip_blocks :
    centerOneAllImagValues=
      centerOneLeftImagStripBlocks.map (joinDiagonalStrips (centerOnePackedRadix:ℤ) 8) := rfl

theorem center_one_left_imag_tape_read :
    (centerOneAllImagValues.map Prod.fst).sum=
      eval centerOneLeftImagTape ((centerOnePackedRadix:ℤ)^8) := by
  rw [center_one_imag_values_of_strip_blocks,List.map_map]
  simpa only [Function.comp_def,centerOneLeftImagTape] using
    center_one_band_sum_by_strips (centerOnePackedRadix:ℤ) 8 centerOneLeftImagStripBlocks

private abbrev rhsImag : ZP := centerOneRhsImagTape (centerOnePackedRadix:ℤ)

private theorem left_imag_length : centerOneLeftImagTape.length=6 := by decide
private theorem right_imag_length : rhsImag.length=6 := by decide

private theorem imag_stripe_zero : centerOneLeftImagTape.getD 0 0=rhsImag.getD 0 0 := by decide
private theorem imag_stripe_one : centerOneLeftImagTape.getD 1 0=rhsImag.getD 1 0 := by decide
private theorem imag_stripe_two : centerOneLeftImagTape.getD 2 0=rhsImag.getD 2 0 := by decide
private theorem imag_stripe_three : centerOneLeftImagTape.getD 3 0=rhsImag.getD 3 0 := by decide
private theorem imag_stripe_four : centerOneLeftImagTape.getD 4 0=rhsImag.getD 4 0 := by decide
private theorem imag_stripe_five : centerOneLeftImagTape.getD 5 0=rhsImag.getD 5 0 := by decide

theorem center_one_imag_tapes_eq :
    centerOneLeftImagTape=centerOneRhsImagTape (centerOnePackedRadix:ℤ) :=
  center_one_six_stripe_tapes_eq left_imag_length right_imag_length
    imag_stripe_zero imag_stripe_one imag_stripe_two imag_stripe_three
    imag_stripe_four imag_stripe_five

theorem center_one_imag_packed_read :
    (centerOneAllImagValues.map Prod.fst).sum=
      Packing.read (centerOnePackedRadix:ℤ) (mulImag centerOneCubicQ actualH1) := by
  calc
    _=eval centerOneLeftImagTape ((centerOnePackedRadix:ℤ)^8) :=
      center_one_left_imag_tape_read
    _=eval (centerOneRhsImagTape (centerOnePackedRadix:ℤ)) ((centerOnePackedRadix:ℤ)^8) :=
      congrArg (fun t : ZP=>eval t ((centerOnePackedRadix:ℤ)^8)) center_one_imag_tapes_eq
    _=_ := center_one_rhs_imag_tape_read (centerOnePackedRadix:ℤ)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
