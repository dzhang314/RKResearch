module

public import RKCert.ReviewedNative.SDIRK8FourQ7ZInterpPage028

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7ZInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

theorem fitfHull (g z : K) (p : Point cs g z) : ShapeReads ((FourQ7ZPay.Q g z).hull++[1]) false g (val D7F.v_root g z) (chart cs false g z).h (chart cs false g z).j blank := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_fHull0 g z p).symm.trans (zero_atom g z)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_fHull3 g z p).symm.trans (zero_atom g z)) ((h_fHull4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_fHull1 g z p).symm.trans (zero_atom g z)
  · rw [linear_from_node]
    exact (h_fHull2 g z p).symm.trans (zero_atom g z)

theorem fitfFront (g z : K) (p : Point cs g z) : ShapeReads (FourQ7ZPay.Q g z).front false g (val D7F.v_root g z) (chart cs false g z).h (chart cs false g z).j (FourQ7ZPay.fScore g z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_fFront0 g z p).symm.trans (h_fg2 g z p)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_fFront3 g z p).symm) ((h_fFront4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_fFront1 g z p).symm
  · rw [linear_from_node]
    exact (h_fFront2 g z p).symm

theorem fitfRear (g z : K) (p : Point cs g z) : ShapeReads (FourQ7ZPay.Q g z).rear false g (val D7F.v_root g z) (chart cs false g z).h (chart cs false g z).j blank := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_fRear0 g z p).symm.trans (zero_atom g z)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_fRear3 g z p).symm.trans (zero_atom g z)) ((h_fRear4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_fRear1 g z p).symm.trans (zero_atom g z)
  · rw [linear_from_node]
    exact (h_fRear2 g z p).symm.trans (zero_atom g z)

theorem fitbHull (g z : K) (p : Point cs g z) : ShapeReads ((FourQ7ZPay.Q g z).hull++[1]) true g (0) (chart cs true g z).h (chart cs true g z).j blank := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_bHull0 g z p).symm.trans (zero_atom g z)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_bHull3 g z p).symm.trans (zero_atom g z)) ((h_bHull4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_bHull1 g z p).symm.trans (zero_atom g z)
  · rw [linear_from_node]
    exact (h_bHull2 g z p).symm.trans (zero_atom g z)

theorem fitbFront (g z : K) (p : Point cs g z) : ShapeReads (FourQ7ZPay.Q g z).front true g (0) (chart cs true g z).h (chart cs true g z).j blank := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_bFront0 g z p).symm.trans (zero_atom g z)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_bFront3 g z p).symm.trans (zero_atom g z)) ((h_bFront4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_bFront1 g z p).symm.trans (zero_atom g z)
  · rw [linear_from_node]
    exact (h_bFront2 g z p).symm.trans (zero_atom g z)

theorem fitbRear (g z : K) (p : Point cs g z) : ShapeReads (FourQ7ZPay.Q g z).rear true g (0) (chart cs true g z).h (chart cs true g z).j (FourQ7ZPay.bScore g z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [linear_from_node]
    exact (h_bRear0 g z p).symm.trans (h_bg2 g z p)
  · rw [quadratic_from_powers]
    exact Prod.ext ((h_bRear3 g z p).symm.trans (zero_atom g z)) ((h_bRear4 g z p).symm.trans (zero_atom g z))
  · rw [linear_from_node]
    exact (h_bRear1 g z p).symm
  · rw [linear_from_node]
    exact (h_bRear2 g z p).symm


end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ7ZInterp
