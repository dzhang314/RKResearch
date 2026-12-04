module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorColumns
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay

def regularSeparationPower : ZP := [-512,2304,-4608,5376,-4032,2016,-672,144,-18,1]

set_option exponentiation.threshold 640 in
set_option maxRecDepth 4096 in
theorem regular_deflation_checked :
    Packing.equalCheck (2^576) (.atom regularRawR)
      (.times (.atom regularSeparationPower) (.atom regularDeflatedR))=true := by
  decide

theorem regular_deflated_root {K : Type*} [Field K] (u : K)
    (live : u-2≠0) (zero : IntegerPolyRootReplay.eval regularRawR u=0) :
    IntegerPolyRootReplay.eval regularDeflatedR u=0 := by
  have e := Packing.eq_of_packed u regular_deflation_checked
  change IntegerPolyRootReplay.eval regularRawR u =
    IntegerPolyRootReplay.eval regularSeparationPower u*IntegerPolyRootReplay.eval regularDeflatedR u at e
  have sep : IntegerPolyRootReplay.eval regularSeparationPower u=(u-2)^9 := by
    simp only [regularSeparationPower,IntegerPolyRootReplay.eval,Int.cast_neg,Int.cast_ofNat,Int.cast_one,
      mul_zero,add_zero]
    ring
  rw [zero,sep] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 9 live)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
