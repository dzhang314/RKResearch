module

public import RKCert.ReviewedNative.SDIRK8BlindReads28Page020

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

/-- All five paid/reference ordinates and both unnormalized ordinary-tree squares. -/
theorem square_pair (g z : K) (p : Point cs g z) :
    val sample_sq0 g z=BlindProducts.Ksquare g (val (X cs) g z) 0 ∧
    val sample_sq1 g z=BlindProducts.Ksquare g (val (X cs) g z) 1 :=
  ⟨h_square0 g z p,h_square1 g z p⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.BlindReads28
