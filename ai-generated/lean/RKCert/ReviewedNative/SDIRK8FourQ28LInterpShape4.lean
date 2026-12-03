module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpShape3

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

theorem fitbFront (g z : K) (p : Point cs g z) : ShapeReads (FourQ28LPay.Q g z).front true g (val D28R.v_root g z) (chart cs true g z).h (chart cs true g z).j blank := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_bFront0 g z p).symm.trans (zero_atom g z)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_bFront3 g z p).symm.trans (zero_atom g z)) ((h_bFront4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_bFront1 g z p).symm.trans (zero_atom g z)
  · rw [linear_from_node]
    exact (h_bFront2 g z p).symm.trans (zero_atom g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
