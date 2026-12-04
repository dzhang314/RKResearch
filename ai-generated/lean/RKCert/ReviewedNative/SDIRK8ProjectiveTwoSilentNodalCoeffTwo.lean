module

public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoSilentNodalTailOne
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoSilentNodalTailTwo
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoSilentNodalTailThree

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentTwo
open Graded.VerticalSexticProjection.Two IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem h2_receipt : GridCircuit.check h2Circuit=true := by decide

theorem h2_read {K : Type*} [Field K] [CharZero K] (g v : K) :
    Bivariate.value g v h2=Silent.coeffAt dataTwo g v g 2:=by
  have h:=GridCircuit.vanishes g v _ h2_receipt
  change atPoint g v (Silent.coeffGate dataTwo 2 t1 t2 t3)-Bivariate.value g v h2=0 at h
  rw [Silent.coeffGate_read dataTwo g v g _ _ _ _ (t1_read g v) (t2_read g v) (t3_read g v)] at h
  exact (sub_eq_zero.mp h).symm

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentTwo
