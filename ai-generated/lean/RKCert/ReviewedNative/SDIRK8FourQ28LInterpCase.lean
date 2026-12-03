module

public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpShape5

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

theorem actual_case (g z : K) (p : Point cs g z) : CasePaid cs false g z := by
  let e : Evidence K:=⟨FourQ28LPay.Q g z,FourQ28LPay.M g z,FourQ28LPay.fScore g z,FourQ28LPay.bScore g z,FourQ28LCore.UM g z,FourQ28LCore.VM g z⟩
  refine ⟨e,⟨FourQ28LPay.fPaid g z p,fitfHull g z p,fitfFront g z p,fitfRear g z p⟩,
    ⟨FourQ28LPay.bPaid g z p,fitbHull g z p,fitbFront g z p,fitbRear g z p⟩,FourQ28LPay.paid_rows g z p,?_⟩
  exact FourQ28LCore.original_minors g z p (FourQ28LPay.W g z)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LInterp
