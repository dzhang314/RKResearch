module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalTailOne
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalTailTwo
public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalTailThree

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
open Graded.VerticalSexticProjection.One IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem h0_receipt : GridCircuit.check h0Circuit=true := by decide

theorem h0_read {K : Type*} [Field K] [CharZero K] (g v : K) :
    Bivariate.value g v h0=Silent.coeffAt dataOne g v (2*g) 0:=by
  have h:=GridCircuit.vanishes g v _ h0_receipt
  change atPoint g v (Silent.coeffGate dataOne 0 t1 t2 t3)-Bivariate.value g v h0=0 at h
  rw [Silent.coeffGate_read dataOne g v (2*g) _ _ _ _ (t1_read g v) (t2_read g v) (t3_read g v)] at h
  exact (sub_eq_zero.mp h).symm

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
