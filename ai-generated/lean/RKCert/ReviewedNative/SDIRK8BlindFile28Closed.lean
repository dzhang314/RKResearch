module

public import RKCert.ReviewedNative.SDIRK8BlindFile28Page040

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

open BlindProducts BlindProducts.DonorGrid

theorem valid (g z : K) (p : Point cs g z) :
    BlindProducts.FileValid (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) := by
  refine ⟨unit_of_prod (e_xunit g z p),unit_of_prod (e_zunit g z p),?_,unit_of_prod (e_runit0 g z p),unit_of_prod (e_runit1 g z p),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    exact unit_of_prod (e_distinct g z p) (sub_eq_zero.mpr h.symm)
  · exact (BlindReads28.h_y0 g z p).symm.trans (h_charge0 g z p)
  · exact (BlindReads28.h_y1 g z p).symm.trans (h_charge1 g z p)
  · exact (h_cread0 g z p).symm.trans (h_crossCharge0 g z p)
  · exact (h_cread1 g z p).symm.trans (h_crossCharge1 g z p)
  · exact (h_scaleCharge0 g z p).symm
  · exact (h_scaleCharge1 g z p).symm
  · intro i
    cases i with
    | zero=>exact e_unitRatio0 g z p
    | first=>exact e_unitRatio1 g z p
    | second=>exact e_unitRatio2 g z p
  · intro i
    cases i with
    | zero=>exact e_den0 g z p
    | first=>exact e_den1 g z p
    | second=>exact e_den2 g z p
  · apply opening_all
    intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_oL0 g z p).symm.trans (h_oR0 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_oL1 g z p).symm.trans (h_oR1 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_oL2 g z p).symm.trans (h_oR2 g z p)

theorem closes (g z : K) (p : Point cs g z) : BlindProducts.CaseClosed cs g z := by
  refine ⟨file g z,valid g z p,?_⟩
  have hraw:=raw_all (file g z) g (val (X cs) g z) (val (DonorChart.Y cs) g z) (BlindBez28.A g z) (by
    intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw0 g z p).symm.trans (h_sampleA0 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw1 g z p).symm.trans (h_sampleA1 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw2 g z p).symm.trans (h_sampleA2 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw3 g z p).symm.trans (h_sampleA3 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw4 g z p).symm.trans (h_sampleA4 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw5 g z p).symm.trans (h_sampleA5 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleRaw6 g z p).symm.trans (h_sampleA6 g z p))
  have href:=reflected_all (BlindBez28.A g z) (BlindBez28.B g z) (by
    intro i
    fin_cases i
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect0 g z p).symm.trans (h_sampleB0 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect1 g z p).symm.trans (h_sampleB1 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect2 g z p).symm.trans (h_sampleB2 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect3 g z p).symm.trans (h_sampleB3 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect4 g z p).symm.trans (h_sampleB4 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect5 g z p).symm.trans (h_sampleB5 g z p)
    · simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using (h_sampleReflect6 g z p).symm.trans (h_sampleB6 g z p))
  intro t a b
  apply BlindBez28.no_shared_root g z p t
  · exact (hraw t).symm.trans a
  · exact (href t).symm.trans ((hraw (2-t)).symm.trans b)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindFile28
