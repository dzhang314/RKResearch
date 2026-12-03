module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSpectrum
public import RKCert.ReviewedNative.SDIRK8SingleRatioOneUnit
public import RKCert.ReviewedNative.SDIRK8SingleRatioTwoUnit

@[expose] public section

/-! On each singly vertical locus the original nonvertical end is a rational function of the diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords ShiftedProbes Graded.VerticalSexticProjection IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

theorem actual_single_vertical_ratio (o : HasOrder 8 A b) (w : s ≤ 10) (lo : A.IsLowerTriangular)
    (ng : g ≠ 0) (hd : ∀ i,A i i = g) (walk : ∃ j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.t = g → eval One.ratioSlope g ≠ 0 ∧ F.u/g = -(eval One.ratioIntercept g)/eval One.ratioSlope g) ∧
      (F.u = g → eval One.ratioSlope g ≠ 0 ∧ F.t/g = -(eval One.ratioIntercept g)/eval One.ratioSlope g) ∧
      (F.t = 2*g → eval Two.ratioSlope g ≠ 0 ∧ F.u/g = -(eval Two.ratioIntercept g)/eval Two.ratioSlope g) ∧
      (F.u = 2*g → eval Two.ratioSlope g ≠ 0 ∧ F.t/g = -(eval Two.ratioIntercept g)/eval Two.ratioSlope g) := by
  obtain ⟨F,e,ofr,ore,tfr,tre⟩ := actual_single_vertical_spectrum o w lo ng hd walk
  exact ⟨F,e,fun h => One.ratio_at_common_root _ _ (ofr h).1 (ofr h).2,
    fun h => One.ratio_at_common_root _ _ (ore h).1 (ore h).2,
    fun h => Two.ratio_at_common_root _ _ (tfr h).1 (tfr h).2,
    fun h => Two.ratio_at_common_root _ _ (tre h).1 (tre h).2⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
