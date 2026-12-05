module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingClockMatch
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingHMatch
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHBezout

@[expose] public section

/-! The actual opposite-leading clock and raw incidence coefficients
cannot vanish together in any residue extension of F1031 at the
specified first opening. The entire H grid is now checked; no
numerical, rank, diagonal-unit or valuation hypothesis is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

theorem leading_h_eval_in_extension (f : ZMod 1031→+*R) (g : R) :
    leadingArchiveRawI3 g 559=IntegerPolyRootReplay.eval hBlocks.flatten g := by
  let ρ := eval₂RingHom f g
  have eg : ρ (X:(ZMod 1031)[X])=g := by
    change (X:(ZMod 1031)[X]).eval₂ f g=g
    exact eval₂_X f g
  have eu : ρ (C (559:ZMod 1031))=(559:R) := by
    change (C (559:ZMod 1031)).eval₂ f g=(559:R)
    rw [eval₂_C,map_ofNat]
  have read:=leading_archive_raw_I3_map ρ (X:(ZMod 1031)[X]) (C (559:ZMod 1031))
  rw [leading_h_eq_receipt,eg,eu] at read
  have receipt : ρ receiptHPoly=IntegerPolyRootReplay.eval hBlocks.flatten g := by
    unfold receiptHPoly
    rw [map_horner,eg]
  exact read.symm.trans receipt

/-- The actual cap and coefficient, rather than a manufactured
degree-truncated replacement of the whole raw polynomial. -/
theorem archive_raw_opposite_I3_top_1031 (f : ZMod 1031→+*R) (g : R) :
    AtCap (archiveRawOppositeI3 g 559) 348 (IntegerPolyRootReplay.eval hBlocks.flatten g) := by
  rw [←leading_h_eval_in_extension f g]
  exact archive_raw_opposite_I3_top g 559

/-- The actual two prescribed coefficients have no common zero
even after arbitrary extension of the residue field. -/
theorem actual_leading_lh_no_common_root [Nontrivial R]
    (f : ZMod 1031→+*R) (g : R) :
    ¬((archiveOppositeS g 559).coeff 18=0 ∧ (archiveRawOppositeI3 g 559).coeff 348=0) := by
  have z : ((1031:ℕ):ZMod 1031)=0 := by decide
  have hp : ((1031:ℕ):R)=0 := by simpa only [map_natCast,map_zero] using congrArg f z
  rw [(archive_opposite_S_top_1031 g hp).2,(archive_raw_opposite_I3_top_1031 f g).2]
  exact receipt_lh_no_common_root g hp

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
